import Init.Data.List.Lemmas

theorem unit_list_readback {xs : List Nat} {ys : List (Option Nat)} (i : Nat)
    (hi : i < xs.length) (h : ys = xs.map some) : some xs[i]! = ys[i]! := by
  rw [h]
  have hm : i < (xs.map some).length := by
    simpa only [List.length_map] using hi
  rw [getElem!_pos (xs.map some) i hm, List.getElem_map, getElem!_pos xs i hi]

#print axioms unit_list_readback
