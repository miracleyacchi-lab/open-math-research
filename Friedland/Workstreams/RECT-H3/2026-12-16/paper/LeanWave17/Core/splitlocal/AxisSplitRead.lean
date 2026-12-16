import AxisSplitSlots

/-! One row detects a pivot coordinate at any private mark whose
substitution by the pivot preserves the slot capacities. -/
namespace RectangularH3.AxisGraph.Split
open Nodal Gale Pivot
noncomputable section
variable {I B A G : Type} [Fintype I] [Fintype B] [Fintype A]
variable [DecidableEq A] [DecidableEq B] [DecidableEq I]
variable {p : B ⊕ A → G} {v : B ⊕ A → ℂ} {r : G → B} {w : G → ℂ}

def replace (e : I ↪ B) (k : I) (u : B) (hu : ∀ i, e i≠u) : I ↪ B :=
  ⟨fun i => if i=k then u else e i, by
    intro i j h
    change (if i=k then u else e i) = (if j=k then u else e j) at h
    by_cases hi : i=k <;> by_cases hj : j=k
    · exact hi.trans hj.symm
    · rw [if_pos hi,if_neg hj] at h
      exact False.elim (hu j h.symm)
    · rw [if_neg hi,if_pos hj] at h
      exact False.elim (hu i h)
    · rw [if_neg hi,if_neg hj] at h
      exact e.injective h⟩

theorem read_private (e : I ↪ B) (k : I) (u : B) (hu : ∀ i, e i≠u)
    (g : G) (hg : e k=r g) (hv : Function.Injective v)
    (H : Simultaneous (realMarks (replace e k u hu) A) p v w)
    (F : I → B → Row A → ℂ) (hF : ∀ i, Ann (left p r v w) (right p r) (.inl (e i)) (F i))
    (P : B → Row A → ℂ) (hP : Ann (left p r v w) (right p r) (.inl u) P)
    (hs : ∀ b a, (∑ i, F i b a)+P b a=0) : P (r g) none=0 := by
  let U (i : I) := if i=k then P else F i
  have hU (i : I) : Ann (left p r v w) (right p r) (.inl (replace e k u hu i)) (U i) := by
    change Ann (left p r v w) (right p r) (.inl (if i=k then u else e i)) (if i=k then P else F i)
    by_cases h : i=k
    · simpa only [if_pos h] using hP
    · simpa only [if_neg h] using hF i
  have sum (b : B) (a : Row A) (hz : F k b a=0) : ∑ i, U i b a=0 := by
    have hh := hs b a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),hz,zero_add,add_comm] at hh
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    refine Eq.trans ?_ hh
    congr 1
    · simp [U]
    · exact Finset.sum_congr rfl (fun i hi => by simp only [U,if_neg (Finset.mem_erase.mp hi).1])
  have hz : F k (r g) none=0 := by rw [← hg]; exact mark_zero (hF k) _
  have hh (z : B ⊕ A) (he : p z=g) :
      ∑ i, U i (read p r z).1 (read p r z).2=0 := by
    apply sum
    rw [read_eq hv (hF k),he,hz,mul_zero]
  simpa only [U,if_true] using read_at hv H U hU g (sum _ _ hz) hh k

#print axioms read_private
end
end RectangularH3.AxisGraph.Split
