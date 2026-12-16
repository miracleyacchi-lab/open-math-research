import PairNumbers39
import PairRoutes39
import SplitLeaf26

/-! Both two-slack endpoints, via their genuine sixteen leaves.
These statements do not use modular arithmetic or rank reflection. -/
namespace RectangularH3.Split26.Pair39
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
theorem paired_grid_120 : GridSpan 12 120 124 703 := by
  let J := Fin 60 ⊕ Fin 60
  let S := Fin 349 ⊕ Fin 337
  let d : S := .inl 0
  let e : S := .inr 0
  have ne : d ≠ e := by simp [d,e]
  have high0 : Marked (Fin 12) (Fin 60) (Fin 121) (Fin 349) (Fin 0)
      (Fin 0 ⊕ Fin 337) (Fin 2) 0 (.inr 0) := by
    refine mark_ready 11 60 21 100 60 19 38 2 288 279
      (route_sound small_realized route120_2)
      (route_sound small_realized route120_3)
      (route_sound small_realized route120_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  have high1 : Marked (Fin 12) (Fin 60) (Fin 121) (Fin 337) (Fin 0)
      (Fin 0 ⊕ Fin 349) (Fin 15) 0 (.inr 0) := by
    refine mark_ready 11 60 16 105 60 14 12 15 276 322
      (route_sound small_realized route120_5)
      (route_sound small_realized route120_6)
      (route_sound small_realized route120_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  have high : Paired (Fin 12) J (Fin 121) S (Fin 0 ⊕ Fin 0) (Fin 0)
      (Fin 0 ⊕ Fin 17) d e := by
    refine pairedC (pair_second_axis 0 0 high0 high1) (ec ?_)
    simp
  have low : Extra (Fin 12) J (Fin 3) (Fin 17) (Fin 0) (Fin 0)
      (Fin 0 ⊕ S) (.inr d) (.inr e) := by
    refine low_ready 12 119 3 17 5 679
      (route_sound small_realized route120_0)
      (route_sound small_realized route120_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [ne])
    all_goals simp [J,S]
  have h := paired_join d e ne low high
  apply grid_of_realized
  refine realized_relabel (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) h
  all_goals simp [J,S]

#print axioms paired_grid_120
theorem paired_grid_139 : GridSpan 12 139 141 811 := by
  let J := Fin 68 ⊕ Fin 71
  let S := Fin 382 ⊕ Fin 406
  let d : S := .inl 0
  let e : S := .inr 0
  have ne : d ≠ e := by simp [d,e]
  have high0 : Marked (Fin 12) (Fin 68) (Fin 137) (Fin 382) (Fin 0)
      (Fin 0 ⊕ Fin 406) (Fin 15) 0 (.inr 0) := by
    refine mark_ready 11 68 75 62 136 72 232 15 245 101
      (route_sound small_realized route139_2)
      (route_sound small_realized route139_3)
      (route_sound small_realized route139_4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  have high1 : Marked (Fin 12) (Fin 71) (Fin 137) (Fin 406) (Fin 0)
      (Fin 0 ⊕ Fin 382) (Fin 8) 0 (.inr 0) := by
    refine mark_ready 11 71 37 100 72 35 109 8 333 237
      (route_sound small_realized route139_5)
      (route_sound small_realized route139_6)
      (route_sound small_realized route139_7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
    all_goals simp
  have high : Paired (Fin 12) J (Fin 137) S (Fin 0 ⊕ Fin 0) (Fin 0)
      (Fin 0 ⊕ Fin 23) d e := by
    refine pairedC (pair_second_axis 0 0 high0 high1) (ec ?_)
    simp
  have low : Extra (Fin 12) J (Fin 4) (Fin 23) (Fin 0) (Fin 0)
      (Fin 0 ⊕ S) (.inr d) (.inr e) := by
    refine low_ready 12 138 4 23 5 781
      (route_sound small_realized route139_0)
      (route_sound small_realized route139_1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [ne])
    all_goals simp [J,S]
  have h := paired_join d e ne low high
  apply grid_of_realized
  refine realized_relabel (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) h
  all_goals simp [J,S]

#print axioms paired_grid_139
end RectangularH3.Split26.Pair39
