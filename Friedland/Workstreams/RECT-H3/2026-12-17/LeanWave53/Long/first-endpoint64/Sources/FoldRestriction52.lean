import FoldLayout52
import RelationKernel28
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Restriction to the moving contacts factors through the span of all
word values modulo the outside labels. The quotient on the right is taken
separately at each owner, with no independence assumption between owners. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {U V O : Type} [AddCommGroup U] [AddCommGroup V]
  [Module ℂ U] [Module ℂ V] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [Fintype O]
  {k d g r H ℓ : ℕ}

theorem fold_dimension52 (S : Submodule ℂ U) (hs : finrank ℂ S=r+H)
    (hr : Fintype.card O+ℓ=r) (R : O → U) (hi : LinearIndependent ℂ R) (hr' : ∀ o, R o ∈ S)
    (Y : Fin k → Fin d → U) (hy : ∀ i j, Y i j ∈ S)
    (A : Fin k → Submodule ℂ V) (ha : ∀ i, finrank ℂ (V ⧸ A i) = g)
    (hm : ∀ W : Fin k → Fin d → V, ∃ G : U →ₗ[ℂ] V,
      (∀ o, G (R o) = 0) ∧ ∀ i j, W i j - G (Y i j) ∈ A i) :
    k*d*g ≤ (H+ℓ)*finrank ℂ V := by
  let Z := Submodule.span ℂ (Set.range R)
  have hsub : Z ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨o,rfl⟩
    exact hr' o)
  let Q := S.map Z.mkQ
  have hq : finrank ℂ Q = H+ℓ := by
    have h := quotient_above28 S Z hsub
    have hz : finrank ℂ Z = Fintype.card O := finrank_span_eq_card hi
    change finrank ℂ Q + finrank ℂ Z = _ at h
    omega
  let X (i : Fin k) (j : Fin d) : Q := ⟨Z.mkQ (Y i j),⟨Y i j,hy i j,rfl⟩⟩
  let T : (Q →ₗ[ℂ] V) →ₗ[ℂ] (∀ i : Fin k, Fin d → (V ⧸ A i)) :=
    { toFun := fun F i j => (A i).mkQ (F (X i j))
      map_add' := by intro F G; funext i j; simp
      map_smul' := by intro c F; funext i j; simp }
  have ht : Function.Surjective T := by
    intro W
    choose W' hW using fun i j => Submodule.mkQ_surjective (A i) (W i j)
    obtain ⟨G,hG,hG'⟩ := hm W'
    have hker : Z ≤ LinearMap.ker G := Submodule.span_le.mpr (by
      rintro _ ⟨o,rfl⟩
      exact LinearMap.mem_ker.mpr (hG o))
    refine ⟨(Z.liftQ G hker).comp Q.subtype,?_⟩
    funext i j
    change (A i).mkQ (G (Y i j)) = W i j
    have h : (A i).mkQ (W' i j - G (Y i j)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hG' i j)
    rw [map_sub,hW,sub_eq_zero] at h
    exact h.symm
  have hdim : finrank ℂ (∀ i : Fin k, Fin d → (V ⧸ A i)) = k*d*g := by
    simp [finrank_pi_fintype,ha,Nat.mul_assoc]
  have h := LinearMap.finrank_le_finrank_of_surjective ht
  rwa [hdim,finrank_linearMap,hq] at h

#print axioms fold_dimension52
end
end RectangularH3.FortyEight

/-! Shared finite-dimensional coordinates, valid independently of the chosen layout. -/
namespace RectangularH3.FortyEight.Layout52
open Module
noncomputable section
variable {a b : ℕ}

def coord (q : FCell52 a b) : Pair31 a b →ₗ[ℂ] ℂ :=
  (LinearMap.proj q.2 : (Fin a → ℂ) →ₗ[ℂ] ℂ).comp
    (LinearMap.proj q.1 : Pair31 a b →ₗ[ℂ] (Fin a → ℂ))
def basis52 (q : FCell52 a b) : Pair31 a b := outer52 (atom52 q.2) (atom52 q.1)

theorem coord_expand (x : Pair31 a b) : ∑ t, coord t x • basis52 t = x := by
  funext j i
  simp [Fintype.sum_prod_type,coord,basis52,outer52,atom52,Pi.single_apply,
    mul_ite]

theorem independent_extension52 {ι U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (Y : ι → U) (hy : LinearIndependent ℂ Y)
    (W : ι → V) :
    ∃ F : U →ₗ[ℂ] V, ∀ j, F (Y j) = W j := by
  classical
  let L := Finsupp.linearCombination ℂ Y
  have hh : LinearMap.ker L=⊥ := linearIndependent_iff_ker.mp hy
  refine ⟨(Finsupp.linearCombination ℂ W).comp L.leftInverse,?_⟩
  intro j
  have he : L (Finsupp.single j 1)=Y j := by simp [L]
  rw [LinearMap.comp_apply,← he,LinearMap.leftInverse_apply_of_inj hh]
  simp

#print axioms independent_extension52
end
end RectangularH3.FortyEight.Layout52
