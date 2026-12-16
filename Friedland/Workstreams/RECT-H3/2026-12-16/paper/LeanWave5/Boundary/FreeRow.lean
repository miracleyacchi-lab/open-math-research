import FourEven

/-! A genuinely appended row with constant-form radial equations. At
all old marked labels its normal value is forced to zero, so direct
independence of the old normals survives in the larger pair list. -/
namespace RectangularH3.Four
open Nodal Model
noncomputable section

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ} (M : Model B n)

abbrev FreeAxes (n : ℕ) := Ax n ⊕ Unit
abbrev FreeLabels := M.Labels ⊕ Off M.g

def freeX : FreeLabels M → FreeAxes n → ℂ
  | .inl l, .inl i => M.X l i
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr _, .inr _ => 1

def freeY : FreeLabels M → B → ℂ
  | .inl l, j => M.Y l j
  | .inr k, j => unit k.val j-unit M.g j

theorem free_column {i : B} {F : B → FreeAxes n → ℂ}
    (h : Ann (freeX M) (freeY M) (.inl (.inl i)) F) (j : B) :
    F j (.inr ()) = 0 := by
  have hbase : F i (.inr ()) = 0 := by
    simpa [freeY,Y,unit,ite_mul] using h.2.1 (.inr ())
  have he (k : B) : F k (.inr ()) = F M.g (.inr ()) := by
    by_cases hk : k = M.g
    · rw [hk]
    apply sub_eq_zero.mp
    simpa [freeX,freeY,unit,ite_mul,sub_mul,Finset.sum_sub_distrib,Fintype.sum_sum_type]
      using h.1 (.inr ⟨k,hk⟩)
  rw [he j,← he i,hbase]

theorem free_base_ann {i : B} {F : B → FreeAxes n → ℂ}
    (h : Ann (freeX M) (freeY M) (.inl (.inl i)) F) :
    M.MarkAnn i (fun j i => F j (.inl i)) := by
  obtain ⟨hr,ha,hb⟩ := h
  refine ⟨fun q => ?_,fun a => ha (.inl a),fun j => ?_⟩
  · simpa [freeX,freeY,Fintype.sum_sum_type] using hr (.inl q)
  · simpa [freeX,freeY,Fintype.sum_sum_type] using hb j

theorem free_direct {T : Type*} [Fintype T] {s : T → B}
    (h : Direct (fun t => Sum.inl (s t)) M.X M.Y) :
    Direct (fun t => Sum.inl (Sum.inl (s t))) (freeX M) (freeY M) := by
  intro F hF hs t
  have hbase := h (fun q j i => F q j (.inl i)) (fun q => free_base_ann M (hF q))
    (fun j i => hs j (.inl i)) t
  funext j i
  rcases i with i|i
  · exact congrFun (congrFun hbase j) i
  · cases i
    exact free_column M (hF t) j

theorem card_free_labels : Fintype.card (FreeLabels M) =
    Fintype.card M.Labels + (Fintype.card B-1) := by
  change Fintype.card (M.Labels ⊕ Off M.g) = _
  rw [Fintype.card_sum,card_off]

#print axioms free_direct
end
end RectangularH3.Four
