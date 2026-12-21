import X2MassShear0203
import X2CoreLocatedStripes0134
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

namespace RectangularH3.X2
open TensorProduct LinearMap

variable {k E V Z I D : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]

private theorem row_independent_of_mass_readback_0203
    (Y : E →ₗ[k] V) (F : (k × (D →₀ k)) →ₗ[k] V)
    (o : E) (w : D → E) (v : D →₀ k) (diag : D → k)
    (hF : Function.Injective F) (ho : Y o = F (1,v))
    (hw : ∀ d, Y (w d) = F (0,Finsupp.single d 1)) :
    LinearIndependent k (fun j : Option D =>
      match j with
      | none => Y o
      | some d => Y (w d - diag d • o)) := by
  classical
  let u : Option D → k × (D →₀ k) := fun j =>
    match j with
    | none => (1,v)
    | some d => (0,Finsupp.single d 1) - diag d • (1,v)
  have hv : LinearIndependent k u := mass_shear_pair_independent_0203 v diag
  have h : LinearIndependent k (F ∘ u) := hv.map' F (LinearMap.ker_eq_bot.mpr hF)
  have he : F ∘ u = (fun j : Option D => match j with
    | none => Y o
    | some d => Y (w d - diag d • o)) := by
    funext j
    cases j with
    | none => exact ho.symm
    | some d =>
      change F (_ - _ • _) = Y (_ - _ • _)
      simp only [map_sub,map_smul,hw,ho]
  exact Eq.mp (congrArg (fun f : Option D → V => LinearIndependent k f) he) h

private theorem mass_readout_rows_0203 [Fintype D] [FiniteDimensional k V]
    (mass : E →ₗ[k] k) (w : D → E) (ord : I → E) (diag : I → D → k)
    (hw : LinearIndependent k w) (hm : ∀ d,mass (w d) = 0)
    (ho : ∀ h,mass (ord h) = 1)
    (hc : 1 + Fintype.card D ≤ Module.finrank k V) :
    ∃ Y : E →ₗ[k] V, ∀ i, LinearIndependent k
      (fun j : Option D => match j with
       | none => Y (ord i)
       | some d => Y (w d - diag i d • ord i)) := by
  classical
  obtain ⟨R,hR⟩ := (Finsupp.linearCombination k w).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hw)
  have hRw (d : D) : R (w d) = Finsupp.single d 1 := by
    have hh := LinearMap.congr_fun hR (Finsupp.single d (1:k))
    change R (Finsupp.linearCombination k w (Finsupp.single d (1:k))) = _ at hh
    rwa [Finsupp.linearCombination_single,one_smul] at hh
  have hdim : Module.finrank k (k × (D →₀ k)) ≤ Module.finrank k V := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_finsupp_self]
    exact hc
  obtain ⟨F,hF⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let Y : E →ₗ[k] V := F.comp (mass.prod R)
  have hOrd (i : I) : Y (ord i) = F ((1:k), R (ord i)) := by
    change F (mass (ord i),R (ord i)) = _
    rw [ho]
  have hW (d : D) : Y (w d) = F ((0:k),Finsupp.single d 1) := by
    change F (mass (w d),R (w d)) = _
    rw [hm,hRw]
  have hrow (i : I) : LinearIndependent k (fun j : Option D =>
        match j with
        | none => Y (ord i)
        | some d => Y (w d - diag i d • ord i)) :=
    row_independent_of_mass_readback_0203 Y F (ord i) w (R (ord i)) (diag i)
      hF (hOrd i) hW
  exact ⟨Y,hrow⟩

/-- The short (69) witness with one actual second linear map used for all
evaluation slots. Ordinary shears preserve rank, not just one column pivot. -/
theorem leading_short_bank_witness_0203 [Fintype D] [FiniteDimensional k V]
    (mass : E →ₗ[k] k) (w : D → E) (ord : I → E)
    (z : I → Z) (diag : I → D → k)
    (hw : LinearIndependent k w) (hm : ∀ d,mass (w d) = 0)
    (ho : ∀ h,mass (ord h) = 1) (hz : LinearIndependent k z)
    (hc : 1 + Fintype.card D ≤ Module.finrank k V) :
    ∃ Y : E →ₗ[k] V,
      LinearIndependent k (fun u : Sigma (fun _ : I => Option D) =>
        (match u.2 with
         | none => Y (ord u.1)
         | some d => Y (w d - diag u.1 d • ord u.1)) ⊗ₜ[k] z u.1) := by
  obtain ⟨Y,hy⟩ := mass_readout_rows_0203 (V:=V) mass w ord diag hw hm ho hc
  let y : ∀ i : I, Option D → V := fun i j => match j with
    | none => Y (ord i)
    | some d => Y (w d - diag i d • ord i)
  have hy' : ∀ i, LinearIndependent k (y i) := hy
  exact ⟨Y,independent_labeled_stripes_0134 z y hz hy'⟩

#print axioms leading_short_bank_witness_0203
end RectangularH3.X2
