import FortyEightCounts
import FortyEightCutBasis
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Interval.Finset.Fin

/-!
FORTYEIGHT §3: a point of the underlying vector space that separates
one word from every different word of equal or smaller weight, even
after triangular replacement at all positions. The only position
hypothesis concerns the *uncut* list. The field is infinite.
-/
namespace RectangularH3.FortyEight
open Module Finset
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n q a : ℕ}

def Joint (a : ℕ) (f : Fin n → Fin q → Dual K V) : Prop :=
  ∀ S : Finset (Fin n × Fin q), S.card ≤ a →
    LinearIndepOn K (Function.uncurry f) (S : Set _)

def prefixSet (s : Fin n → Fin q) : Finset (Fin n × Fin q) :=
  univ.biUnion fun i => (Iio (s i)).image (fun j => (i,j))

@[simp] theorem mem_prefixSet (s : Fin n → Fin q) (i : Fin n) (j : Fin q) :
    (i,j) ∈ prefixSet s ↔ j < s i := by
  simp [prefixSet]

theorem prefixSet_card (s : Fin n → Fin q) :
    (prefixSet s).card ≤ ∑ i, (s i).val := by
  apply card_biUnion_le.trans
  exact sum_le_sum fun i _ => card_image_le.trans (Fin.card_Iio (s i)).le

/-- Simultaneously annihilate all earlier forms and avoid all selected
ones. This uses joint position of the original forms only through lists
of size at most a. -/
theorem joint_eval [Infinite K] {f : Fin n → Fin q → Dual K V}
    (h : Joint a f) (s : Fin n → Fin q) (hw : ∑ i, (s i).val < a) :
    ∃ x : V, (∀ i, f i (s i) x ≠ 0) ∧
      ∀ i j, j ≤ s i → ∀ v ∈ before K (f i) j, v x = 0 := by
  classical
  let U := prefixSet s
  let F := Function.uncurry f
  let W := Submodule.span K (F '' (U : Set _))
  have : FiniteDimensional K W :=
    Module.Finite.span_of_finite K (U.finite_toSet.image F)
  have avoid (i : Fin n) : ∃ x ∈ W.dualCoannihilator, f i (s i) x ≠ 0 := by
    by_contra! hx
    have hin : f i (s i) ∈ W.dualCoannihilator.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr hx
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hin
    let p := (i,s i)
    have hp : p ∉ (U : Set _) := by simp [p,U]
    have hcard : (insert p U).card ≤ a :=
      (card_insert_le _ _).trans (Nat.succ_le_of_lt ((prefixSet_card s).trans_lt hw))
    have hI := h (insert p U) hcard
    rw [coe_insert] at hI
    exact hI.notMem_span_of_insert hp hin
  obtain ⟨x,hx,hf⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    W.dualCoannihilator (fun i => f i (s i)) avoid
  refine ⟨x,hf,?_⟩
  intro i j hj v hv
  apply (Submodule.mem_dualCoannihilator _).mp hx v
  have hle : before K (f i) j ≤ W := by
    apply Submodule.span_mono
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨(i,k),(mem_prefixSet s i k).mpr (lt_of_lt_of_le hk hj),rfl⟩
  exact hle hv

/-- Independence is triangular with respect to total index. For a maximal
nonzero coefficient one may evaluate at its separating point. -/
theorem triangular_li {I X : Type*} [Fintype I] (w : I → ℕ) (v : I → X → K)
    (h : ∀ i : I, ∃ x : X, v i x ≠ 0 ∧ ∀ j, j ≠ i → w j ≤ w i → v j x = 0) :
    LinearIndependent K v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hn
  let supp := univ.filter fun i => c i ≠ 0
  obtain ⟨i,hi,hmax⟩ := exists_max_image supp w ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  obtain ⟨x,hx,hzero⟩ := h i
  have hsum := congrFun hc x
  rw [sum_apply, sum_eq_single_of_mem i (mem_univ i)] at hsum
  · exact mul_ne_zero (mem_filter.mp hi).2 hx hsum
  · intro k _ hki
    by_cases hk : c k = 0
    · simp [hk]
    · simp only [Pi.smul_apply, hzero k hki (hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)), smul_zero]

def prodForm (v : Fin n → Dual K V) : V → K := fun x => ∏ i, v i x

theorem corrected_li [Infinite K] {f : Fin n → Fin q → Dual K V} (h : Joint a f)
    (u : Fin n → Fin q → Dual K V) (lost : Fin n → Finset (Fin q))
    (hu : ∀ i j, j ∉ lost i → f i j - u i j ∈ before K (f i) j) :
    LinearIndependent K (fun s : survivors a lost => prodForm fun i => u i (s.val i)) := by
  apply triangular_li (fun s => ∑ i, (s.val i).val)
  intro s
  have hs := mem_survivors.mp s.property
  obtain ⟨x,hx,hzero⟩ := joint_eval h s.val hs.1
  have eq (i : Fin n) (j : Fin q) (hj : j ≤ s.val i) (hn : j ∉ lost i) :
      f i j x = u i j x :=
    sub_eq_zero.mp (hzero i j hj _ (hu i j hn))
  refine ⟨x,?_ ,?_⟩
  · apply prod_ne_zero_iff.mpr
    intro i _
    rw [← eq i _ le_rfl (hs.2 i)]
    exact hx i
  · intro t hne hle
    obtain ⟨i,hi⟩ := earlier (s := s.val) (t := t.val) (fun e => hne (Subtype.ext e)) hle
    apply prod_eq_zero (mem_univ i)
    rw [← eq i _ hi.le ((mem_survivors.mp t.property).2 i)]
    exact hzero i _ le_rfl _ (Submodule.subset_span ⟨t.val i,hi,rfl⟩)

#print axioms joint_eval
#print axioms corrected_li

end
end RectangularH3.FortyEight
