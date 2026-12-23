import StrictRankRange0143
import Plateau
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

/-- The first-axis leaf's excess-deficit inequality forces the precise
central upper width bound. For a=7,8 the entire paper §8.57 upper branch
cannot be live; a=9 has only the part c<2L. -/
theorem first_axes_upper_trim1520 {a b c : ℕ} (hs : Strict a b c)
    (hd : 3*b<deficit a b c) (ha : 7≤a) :
    3*c<(a-3)*L a b ∧ (a≤8→c+6≤2*L a b) ∧ (a=9→c<2*L a b) := by
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  let r:=expected a b c
  let E:=deficit a b c
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  have hp : 0<L a b+c := by unfold L;omega
  obtain ⟨_,h⟩ := (critical_plateau (by omega : 2≤a+b) hr hE.le hp).mp rfl
  have hsum : E+r=a*b := by unfold E r deficit;omega
  change E*c≤r*L a b at h
  have hBound : E*(L a b+c)≤a*b*L a b := by
    calc
      E*(L a b+c)=E*L a b+E*c := by ring
      _ ≤ E*L a b+r*L a b := Nat.add_le_add_left h _
      _ = (E+r)*L a b := by ring
      _ = a*b*L a b := by rw [hsum]
  have hs1 : (3*b)*(L a b+c)<E*(L a b+c) :=
    Nat.mul_lt_mul_of_pos_right hd hp
  have hCancel : b*(3*(L a b+c)) < b*(a*L a b) := by
    calc
      _=(3*b)*(L a b+c) := by ring
      _<E*(L a b+c) := hs1
      _≤a*b*L a b := hBound
      _=_ := by ring
  have hAir : 3*(L a b+c)<a*L a b := Nat.lt_of_mul_lt_mul_left hCancel
  have hEq : a*L a b=(a-3)*L a b+3*L a b := by
    rw [←Nat.add_mul, Nat.sub_add_cancel (by omega : 3≤a)]
  rw [hEq,Nat.mul_add] at hAir
  have hMain : 3*c<(a-3)*L a b := by omega
  refine ⟨hMain,?_,?_⟩
  · intro hSm
    rcases (show a=7∨a=8 by omega) with rfl|rfl
    · norm_num at hMain
      unfold L at *
      omega
    · norm_num at hMain
      by_cases h8:b=8
      · subst b
        by_contra! hbad
        have hL : L 8 8=14 := rfl
        have hbad' : 2*14<c+6 := by simpa only [hL] using hbad
        have hC : 37≤L 8 8+c := by rw [hL];omega
        have hd' : 25≤E := by omega
        have hh : 925≤E*(L 8 8+c) := Nat.mul_le_mul hd' hC
        have hBound' : E*(L 8 8+c)≤896 := by
          calc
            _≤8*8*L 8 8 := hBound
            _=896 := rfl
        omega
      · unfold L at *
        omega
  · intro ha9
    subst a
    norm_num at hMain
    omega

/-- Exact firstAxes conjunct of DirectUnboundedBandResidual1225
and of DirectUnboundedShortSeven1520, retaining the same Q. -/
theorem first_axes_upper_trim_consume1520 (Q : Scope) :
    (∀ {a b c},Strict a b c→Q a b c→L a b+5≤c→3*b<deficit a b c→
      7≤a→a≤12→GridSpan a b c (expected a b c)) ↔
    (∀ {a b c},Strict a b c→Q a b c→L a b+5≤c→3*b<deficit a b c→
      7≤a→a≤12→3*c<(a-3)*L a b→(a≤8→c+6≤2*L a b)→(a=9→c<2*L a b)→
      GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hQ hc hd ha hA _ _ _
    exact h hs hQ hc hd ha hA
  · intro h a b c hs hQ hc hd ha hA
    obtain ⟨h₁,h₂,h₃⟩ := first_axes_upper_trim1520 hs hd ha
    exact h hs hQ hc hd ha hA h₁ h₂ h₃

#print axioms first_axes_upper_trim1520
#print axioms first_axes_upper_trim_consume1520
end RectangularH3.Backwards107
