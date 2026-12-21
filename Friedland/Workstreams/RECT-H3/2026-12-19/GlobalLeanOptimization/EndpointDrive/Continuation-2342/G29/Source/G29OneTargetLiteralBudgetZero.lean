import G29OneTargetLiteralFill0
import Mathlib.Data.List.Count

namespace RectangularH3.G29OneTarget

private theorem count_replicate_unique (v : Nat) (d : Nat → Nat) (L : List Nat)
    (hL : L.Nodup) (hv : v ∈ L) :
    (L.flatMap (fun i => List.replicate (d i) i)).count v = d v := by
  induction L with
  | nil => simp at hv
  | cons x xs ih =>
    obtain ⟨hnot,hx⟩ := List.nodup_cons.mp hL
    rw [List.flatMap_cons,List.count_append]
    rcases List.mem_cons.mp hv with rfl|hv
    · rw [List.count_replicate_self,List.count_eq_zero.mpr]
      · simp
      · intro h
        obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp h
        exact hnot ((List.eq_of_mem_replicate hm) ▸ hx)
    · rw [List.count_replicate,if_neg (by simpa using fun h : x=v => hnot (h ▸ hv)),ih hx hv]
      simp

theorem missing_exact_count2342 (g v : Nat) (hv : v<ell g) :
    (missing g).count v = deficit g v :=
  count_replicate_unique v (deficit g) (List.range (ell g)) List.nodup_range
    (List.mem_range.mpr hv)

theorem zero_literal_exact_budget2342 (v : Fin (ell 0)) :
    (((reserved 0).filter fun z => z.coordinate == v.val).map Reserved.cost).sum +
      (fillerLiteral0.map Prod.fst).count v.val = K 0 := by
  have hplaced := (literal_fill_checked 0 fillerLiteral0 filler_literal_ok_0).1
  rw [hplaced,missing_exact_count2342 _ _ v.isLt]
  have hbound : ∀ v : Fin (ell 0),
       (((reserved 0).filter fun z => z.coordinate == v.val).map Reserved.cost).sum ≤ K 0 := by
    decide +kernel
  have hb := hbound v
  unfold deficit
  omega

#print axioms zero_literal_exact_budget2342
end RectangularH3.G29OneTarget
