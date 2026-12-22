import SharedSpinePhysicalScalarRadials
import Mathlib.LinearAlgebra.TensorProduct.Pi

namespace RectangularH3.SharedSpine
open TensorProduct LinearMap Module
open scoped BigOperators

variable {K I Y U J : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]

noncomputable def scalarPhysicalRows {Y : Type} [AddCommGroup Y] [Module K Y] :
    ((Option I → K) ⊗[K] Y) ≃ₗ[K] (Option I → Y) :=
  (TensorProduct.comm K (Option I → K) Y).trans
    (TensorProduct.piScalarRight K K Y (Option I))

theorem scalar_physical_rows_tmul {Y : Type} [AddCommGroup Y] [Module K Y]
    (u : Option I → K) (y : Y) (i : Option I) :
    scalarPhysicalRows (u ⊗ₜ[K] y) i = u i • y := by
  simp [scalarPhysicalRows]

/-- The coordinate description is the actual tensor quotient map, not
an arbitrary row-array surrogate. -/
theorem scalar_physical_row_sum {Y U : Type} [AddCommGroup Y] [Module K Y]
    [AddCommGroup U] [Module K U]
    (Q₀ : Y →ₗ[K] U) (Q : I → Y →ₗ[K] U) (x : (Option I → K) ⊗[K] Y) :
    scalarTangentPreRaw Q₀ Q x =
      ∑ l : Option I, l.elim Q₀ Q (scalarPhysicalRows x l) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u y =>
    simp [scalarTangentPreRaw, Fintype.linearCombination_apply, scalar_physical_rows_tmul]
  | add x v hx hv =>
    simp [hx,hv,Finset.sum_add_distrib]

omit [Fintype J] [DecidableEq J] in
theorem scalar_physical_read_row
    (x : (Option I → K) ⊗[K] (Y × (J→K))) (i : I) (j : J) :
    scalarPhysicalRead x (i,j) = (scalarPhysicalRows x (some i)).2 j := by
  classical
  unfold scalarPhysicalRead
  simp only [LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  rw [scalar_physical_row_sum,Fintype.sum_option]
  simp only [Option.elim_none,Option.elim_some,LinearMap.zero_apply,zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

/-- After removing the literal principal/ordinary scalar radials, the
remaining kernel has no scalar coordinate, including row zero: that
last slot vanishes by the scalar component of the genuine quotient. -/
theorem scalar_physical_core_recovery (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U)
    (C : J → I → U × (J→K))
    (x : (Option I → K) ⊗[K] (Y × (J→K))) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => C j l)
    (scalarTangentPreRaw Q₀ Q x = 0 ∧ scalarPhysicalRead x = 0) →
      (∀ l, (scalarPhysicalRows x l).2 = 0) := by
  classical
  dsimp only
  rintro ⟨hx,hr⟩ l
  have hs (i : I) : (scalarPhysicalRows x (some i)).2 = 0 := by
    funext j
    rw [← scalar_physical_read_row,hr]
    rfl
  cases l with
  | some i => exact hs i
  | none =>
    rw [scalar_physical_row_sum,Fintype.sum_option] at hx
    have hsum : (∑ i : I,
      scalarRow (F i) (fun j => C j i) (scalarPhysicalRows x (some i))).2 = 0 := by
      rw [Prod.snd_sum]
      apply Finset.sum_eq_zero
      intro i _
      have he : scalarPhysicalRows x (some i) =
          ((scalarPhysicalRows x (some i)).1,0) := Prod.ext rfl (hs i)
      rw [he,scalarRow_core]
    have hQ : ∀ y z, (scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
        (y,z)).2 = z := by
      intro y z
      simp only [scalarRow, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply,
        Prod.snd_add, zero_add, Fintype.linearCombination_apply, Prod.snd_sum, Prod.smul_snd]
      simpa only [Pi.basisFun_apply,Pi.basisFun_repr] using (Pi.basisFun K J).sum_repr z
    have hz := congrArg Prod.snd hx
    simp only [Option.elim_none,Option.elim_some,Prod.snd_add,Prod.snd_zero] at hz
    rw [hsum,add_zero] at hz
    exact (hQ _ _).symm.trans hz

#print axioms scalar_physical_row_sum
#print axioms scalar_physical_read_row
#print axioms scalar_physical_core_recovery
end RectangularH3.SharedSpine
