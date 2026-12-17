import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The actual two/three-label EVEN receiver test in SIX_ONE §2.
This is in the projected middle/third coordinates. The scalar quotient is the
true divided difference of a linear velocity, not a freely assigned jet. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
noncomputable section

variable {F : Type*} [Field F] {I A C : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq C]

def middleMark (inA : I ↪ A) (h : I) : A → F :=
  Pi.single (inA h) 1

def thirdMark (inC : I ↪ C) (h : I) : C → F :=
  Pi.single (inC h) 1

def linearDerivative (inA : I ↪ A) (node w : I → F) (j : I) (a : A) : F :=
  ∑ h ∈ Finset.univ.erase j,
    w h * ((node h - node j)/(node h - node j)) * middleMark inA h a

theorem linearDerivative_at_mark (inA : I ↪ A) {node w : I → F}
    (hnode : Function.Injective node) (j i : I) :
    linearDerivative inA node w j (inA i) = if i = j then 0 else w i := by
  classical
  rw [linearDerivative]
  have ht (h : I) (hh : h ∈ Finset.univ.erase j) :
      w h * ((node h - node j)/(node h - node j)) * middleMark inA h (inA i) =
        if h = i then w h else 0 := by
    have hj := (Finset.mem_erase.mp hh).1
    rw [div_self (sub_ne_zero.mpr (hnode.ne hj)), mul_one]
    by_cases hi : h=i
    · subst h
      simp [middleMark]
    · have hni : inA h ≠ inA i := inA.injective.ne hi
      simp [middleMark, Pi.single, hi, Ne.symm hni]
  rw [Finset.sum_congr rfl ht]
  classical
  simp [Finset.sum_ite_eq', Finset.mem_erase]

/-- Explicit independence of all actual ordinary and derivative columns at
the same short-cluster configuration. The hypotheses are witnessed for two
and three labels below. -/
theorem small_cluster_coefficients_zero [Nontrivial I]
    (inA : I ↪ A) (inC : I ↪ C) (node w : I → F)
    (hnode : Function.Injective node) (hw : ∀ j, w j ≠ 0)
    (β γ : I → F)
    (hzero : ∀ a c,
      ∑ j, (β j * middleMark inA j a + γ j * linearDerivative inA node w j a) *
        thirdMark inC j c = 0) : β = 0 ∧ γ = 0 := by
  classical
  have hj (j i : I) : β j * middleMark inA j (inA i) +
    γ j * (if i=j then 0 else w i) = 0 := by
    specialize hzero (inA i) (inC j)
    rw [← linearDerivative_at_mark inA hnode j i]
    have ht (k : I) :
        (β k * middleMark inA k (inA i) + γ k * linearDerivative inA node w k (inA i)) *
          thirdMark inC k (inC j) =
        if k=j then β k * middleMark inA k (inA i) +
          γ k * linearDerivative inA node w k (inA i) else 0 := by
      by_cases hk : k=j
      · subst k
        simp [thirdMark]
      · have hkn : inC k ≠ inC j := inC.injective.ne hk
        simp [thirdMark, Pi.single, hk, Ne.symm hkn]
    rw [Finset.sum_congr rfl (fun k _ => ht k)] at hzero
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using hzero
  constructor
  · funext j
    simpa [middleMark] using hj j j
  · funext j
    obtain ⟨i, hi⟩ := exists_ne j
    have hai : inA i ≠ inA j := inA.injective.ne hi
    have hh : γ j * w i = 0 := by
      simpa [middleMark, Pi.single, hi, hai] using hj j i
    exact (mul_eq_zero.mp hh).resolve_right (hw i)

theorem smallClusterTwo_weights :
    ∃ w : Fin 2 → ℂ, (∀ j, w j ≠ 0) ∧ ∑ j, w j = 0 := by
  refine ⟨![1,-1], ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · simp [Fin.sum_univ_two]

theorem smallClusterThree_weights :
    ∃ w : Fin 3 → ℂ, (∀ j, w j ≠ 0) ∧ ∑ j, w j = 0 := by
  refine ⟨![1,1,-2], ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · rw [Fin.sum_univ_three]
    change (1 : ℂ) + 1 + (-2) = 0
    norm_num

#print axioms linearDerivative_at_mark
#print axioms small_cluster_coefficients_zero
#print axioms smallClusterTwo_weights
#print axioms smallClusterThree_weights
end
end RectangularH3.FirstAxes.SixOne
