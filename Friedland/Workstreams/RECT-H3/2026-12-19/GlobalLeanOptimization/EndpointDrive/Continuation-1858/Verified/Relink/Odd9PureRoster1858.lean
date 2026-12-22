import PureNumericRoster1858
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

private def odd9Load1858 (i : Fin 9) : ℕ :=
  (#[55,56,55,56,55,55,55,55,55] : Array ℕ)[i.val]!
private def odd9Class1858 (i : Fin 9) : Fin 2 := if i.val < 4 then 1 else 0
private def odd9Quota1858 (j : Fin 2) (i : Fin 9) : ℕ :=
  if j.val = 0 then (#[34,20,23,21,23,34,34,37,49] : Array ℕ)[i.val]!
  else (#[26,26,26,14,26,26,26,26,26] : Array ℕ)[i.val]!
private def odd9Size1858 (j : Fin 2) : ℕ := if j.val = 0 then 5 else 4
private def odd9Weight1858 (j : Fin 2) : ℕ := if j.val = 0 then 2 else 3
private def odd9Smax1858 (j : Fin 2) : ℕ := if j.val = 0 then 55 else 56
private def odd9Qmax1858 (j : Fin 2) : ℕ := if j.val = 0 then 49 else 26

private def odd9ClassZero1858 : Fin 5 ≃ {i : Fin 9 // odd9Class1858 i = 0} where
  toFun i := ⟨⟨i.val+4, by have := i.isLt; omega⟩,
    by change (if i.val+4 < 4 then (1:Fin 2) else 0) = 0; rw [if_neg (by omega)]⟩
  invFun i := ⟨i.val.val-4,by have := i.val.isLt; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := by
    have hi : 4 ≤ i.val.val := by
      by_contra h
      have hc := i.property
      simp [odd9Class1858,show i.val.val < 4 by omega] at hc
    apply Subtype.ext
    apply Fin.ext
    change i.val.val-4+4=i.val.val
    omega

private def odd9ClassOne1858 : Fin 4 ≃ {i : Fin 9 // odd9Class1858 i = 1} where
  toFun i := ⟨⟨i.val, by have := i.isLt; omega⟩,
    by change (if i.val < 4 then (1:Fin 2) else 0) = 1; rw [if_pos i.isLt]⟩
  invFun i := ⟨i.val.val,by
    by_contra h
    have hc := i.property
    simp [odd9Class1858,h] at hc⟩
  left_inv i := Fin.ext rfl
  right_inv i := Subtype.ext (Fin.ext rfl)

private def odd9ClassRead1858 (j : Fin 2) : Fin (odd9Size1858 j) ≃ {i : Fin 9 // odd9Class1858 i = j} :=
  Fin.cases (motive := fun j => Fin (odd9Size1858 j) ≃ {i : Fin 9 // odd9Class1858 i = j})
    odd9ClassZero1858 (fun k =>
      Fin.cases (motive := fun l => Fin (odd9Size1858 l.succ) ≃ {i : Fin 9 // odd9Class1858 i = l.succ})
        odd9ClassOne1858 (fun z => Fin.elim0 z) k) j

def odd9_108_120_roster1858 : PureNumericRoster1858 9 108 120 497 := by
  refine ⟨?_, 2, odd9Load1858, ?_, odd9Class1858, odd9Quota1858,
    odd9Size1858, odd9Weight1858, odd9Smax1858, odd9Qmax1858, odd9ClassRead1858,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem odd9_108_120_grid1858 : GridSpan 9 108 120 497 :=
  grid_of_pure_numeric_roster1858 odd9_108_120_roster1858

#print axioms odd9_108_120_roster1858
#print axioms odd9_108_120_grid1858
end RectangularH3.EarlyTransport46
