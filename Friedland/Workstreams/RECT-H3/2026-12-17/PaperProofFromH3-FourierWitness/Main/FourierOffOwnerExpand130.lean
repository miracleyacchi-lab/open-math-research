import FourierPhysicalBaseline130

/-! Literal off-owner arm sums may be expanded with zero at every omitted
slot; these zeros are weights only, not virtual physical columns. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
noncomputable section

variable {I J A V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype A] [Fintype J]
  [DecidableEq J]

abbrev OffRoster (p : A → J → Prop) := Σ a : A, {j : J // p a j}

def offArmColumn (p : A → J → Prop) (z : A → I → ℂ) (x : A → V)
    (t : OffRoster p) : I → J → V :=
  rawCodedProduct (z t.1) (x t.1) (Pi.single t.2.val (1:ℂ))

def paddedOffCoeff (p : A → J → Prop) [DecidableRel p]
    (c : OffRoster p → ℂ) (a : A) (j : J) : ℂ :=
  if h : p a j then c ⟨a,j,h⟩ else 0

omit [Fintype A] [Fintype J] [DecidableEq J] in
@[simp] theorem paddedOffCoeff_absent (p : A → J → Prop) [DecidableRel p]
    (c : OffRoster p → ℂ) (a : A) (j : J) (h : ¬p a j) :
    paddedOffCoeff p c a j=0 := dif_neg h

omit [Fintype A] [Fintype J] [DecidableEq J] in
@[simp] theorem paddedOffCoeff_present (p : A → J → Prop) [DecidableRel p]
    (c : OffRoster p → ℂ) (a : A) (j : J) (h : p a j) :
    paddedOffCoeff p c a j=c ⟨a,j,h⟩ := dif_pos h

/-- Every literal arm coefficient sum has the claimed pointwise
zero-padded expansion. The family includes only the present subtype. -/
theorem sum_offArmColumn_apply (p : A → J → Prop) [DecidableRel p]
    (z : A → I → ℂ) (x : A → V) (c : OffRoster p → ℂ) (i : I) (j : J) :
    (∑ t, c t • offArmColumn p z x t) i j =
      ∑ a, (paddedOffCoeff p c a j*z a i) • x a := by
  classical
  simp only [Fintype.sum_sigma,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a j
  · rw [paddedOffCoeff_present p c a j h,Finset.sum_eq_single ⟨j,h⟩]
    · simp [offArmColumn,rawCodedProduct,smul_smul]
    · intro u _ hu
      have hne : j≠u.val := fun e => hu (Subtype.ext e.symm)
      simp [offArmColumn,rawCodedProduct,Pi.single_eq_of_ne hne]
    · simp
  · rw [paddedOffCoeff_absent p c a j h,zero_mul,zero_smul]
    apply Finset.sum_eq_zero
    intro u _
    have hne : j≠u.val := fun e => h (e ▸ u.property)
    simp [offArmColumn,rawCodedProduct,Pi.single_eq_of_ne hne]

#print axioms sum_offArmColumn_apply
end
end RectangularH3.FortyEight.Fourier.Main
