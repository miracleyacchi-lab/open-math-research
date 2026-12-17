import FortyEightArbitraryCuts133
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Interval.Finset.Fin

/-! FORTYEIGHT §3: triangular evaluation of the uncut lists. The
finite joint-position input is on the actual uncut forms, not on
the correlated moving cuts. Adapted from the fixed proof's evaluate step. -/
namespace RectangularH3.FortyEight
open Module Finset
noncomputable section
variable {K X : Type*} [Field K] [Infinite K] [AddCommGroup X] [Module K X]
variable {n q A : ℕ}

def JointPrefix133 (A : ℕ) (f : Fin n → Fin q → Dual K X) : Prop :=
  ∀ S : Finset (Fin n × Fin q), S.card ≤ A →
    LinearIndepOn K (Function.uncurry f) (S : Set _)

def earlyForms133 (s : Fin n → Fin q) : Finset (Fin n × Fin q) :=
  univ.biUnion fun i => (Iio (s i)).image (fun j => (i,j))

@[simp] theorem earlyForms_mem133 (s : Fin n → Fin q) (i : Fin n) (j : Fin q) :
    (i,j) ∈ earlyForms133 s ↔ j < s i := by
  simp [earlyForms133]

theorem earlyForms_card133 (s : Fin n → Fin q) :
    (earlyForms133 s).card ≤ tupleWeight132 s := by
  apply card_biUnion_le.trans
  exact sum_le_sum fun i _ => card_image_le.trans (Fin.card_Iio (s i)).le

theorem parent_eval_sep133 {f : Fin n → Fin q → Dual K X}
    (h : JointPrefix133 A f) (s : Fin n → Fin q) (hw : tupleWeight132 s < A) :
    ∃ x : X, (∀ i, f i (s i) x ≠ 0) ∧
      ∀ i j, j < s i → f i j x = 0 := by
  classical
  let U := earlyForms133 s
  let F := Function.uncurry f
  let W := Submodule.span K (F '' (U : Set _))
  let _ : Module.Finite K W := FiniteDimensional.span_of_finite K (U.finite_toSet.image F)
  have avoid (i : Fin n) : ∃ x ∈ W.dualCoannihilator, f i (s i) x ≠ 0 := by
    by_contra! hx
    have hin : f i (s i) ∈ W.dualCoannihilator.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr hx
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hin
    let p := (i,s i)
    have hp : p ∉ (U : Set _) := by simp [p,U]
    have hcard : (insert p U).card ≤ A :=
      (card_insert_le _ _).trans (Nat.succ_le_of_lt ((earlyForms_card133 s).trans_lt hw))
    have hI := h (insert p U) hcard
    rw [coe_insert] at hI
    exact hI.notMem_span_of_insert hp hin
  obtain ⟨x,hx,hf⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    W.dualCoannihilator (fun i => f i (s i)) avoid
  refine ⟨x,hf,?_⟩
  intro i j hj
  exact (Submodule.mem_dualCoannihilator _).mp hx (f i j)
    (Submodule.subset_span ⟨(i,j),(earlyForms_mem133 s i j).mpr hj,rfl⟩)

theorem parent_low_independent133 {f : Fin n → Fin q → Dual K X} (h : JointPrefix133 A f) :
    LinearIndependent K (fun s : LowIdx132 n q A => oldProduct132
      (fun i j => (f i j : X → K)) s.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hrel j
  by_contra hn
  let S := univ.filter fun i => c i ≠ 0
  obtain ⟨i,hi,hmax⟩ := exists_max_image S (fun s => tupleWeight132 s.val)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  have hwi : tupleWeight132 i.val < A := (mem_filter.mp i.property).2
  obtain ⟨x,hx,hzero⟩ := parent_eval_sep133 h i.val hwi
  have hsum := congrFun hrel x
  rw [sum_apply, sum_eq_single_of_mem i (mem_univ i)] at hsum
  · have hprod : (oldProduct132 (fun i j => (f i j : X → K)) i.val) x ≠ 0 := by
      simp only [oldProduct132,prod_apply]
      exact prod_ne_zero_iff.mpr (fun k _ => hx k)
    exact mul_ne_zero (mem_filter.mp hi).2 hprod hsum
  · intro k _ hki
    by_cases hk : c k = 0
    · simp [hk]
    · have hle := hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)
      have he : ∃ t, k.val t < i.val t := by
        by_contra! hn'
        have hne : ∃ t, i.val t ≠ k.val t := by
          by_contra! hz
          exact hki (Subtype.ext (funext hz).symm)
        obtain ⟨t,ht⟩ := hne
        have hlt : tupleWeight132 i.val < tupleWeight132 k.val :=
          sum_lt_sum (fun t _ => hn' t) ⟨t,mem_univ _,
            lt_of_le_of_ne (hn' t) (fun he => ht (Fin.ext he))⟩
        exact (not_lt_of_ge hle) hlt
      obtain ⟨t,ht⟩ := he
      simp only [Pi.smul_apply,oldProduct132,prod_apply]
      rw [prod_eq_zero (mem_univ t) (hzero t (k.val t) ht),smul_zero]

theorem joint_actual_correlated_cut_bound133
    {f : Fin (n+1) → Fin q → Dual K X} (h : JointPrefix133 A f)
    (C : Fin (n+1) → Submodule K (Fin q → K)) :
    (lowChoices132 (n+1) q A).card ≤
      finrank K (actualCutSpan133 (fun i j => (f i j : X → K)) C) +
        (lowChoices132 n q A).card * ∑ i, (q - finrank K (C i)) :=
  actual_correlated_cut_bound133 _ C (parent_low_independent133 h)

#print axioms parent_eval_sep133
#print axioms joint_actual_correlated_cut_bound133
end
end RectangularH3.FortyEight
