import SmallDeficitInterval0143
namespace RectangularH3
open scoped Nat

theorem small_deficit_plateau_interval0143 {a b c r : Nat} (hs : Strict a b c)
    (hr : 0<r) (hE : r<a*b) :
    expected a b c=r ↔
       (r-1)*L a b/(a*b-r+1)+1≤c ∧ c≤r*L a b/(a*b-r) := by
  have ha:=hs.first
  have hb:=hs.ordered₁
  have hc:=hs.ordered₂
  rw [critical_plateau (a:=a) (b:=b) (c:=c) (r:=r) (by omega) hr (by omega) (by unfold L;omega)]
  rw [Nat.mul_comm (a*b-r+1) c, ←Nat.div_lt_iff_lt_mul (by omega : 0<a*b-r+1),
    Nat.mul_comm (a*b-r) c, ←Nat.le_div_iff_mul_le (by omega : 0<a*b-r)]
  omega

theorem small_deficit_rank_plateau_endpoint0143 {a b c r : Nat} (hs : Strict a b c)
    (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r) :
    let top := min (Upper a b-1) (r*L a b/(a*b-r))
    c≤top ∧ Strict a b top ∧ expected a b top=r := by
  let top := min (Upper a b-1) (r*L a b/(a*b-r))
  have hcu : c≤Upper a b-1 := by have := hs.upper; omega
  obtain ⟨hlo,hhi⟩ := (small_deficit_plateau_interval0143 hs hr hE).mp hc
  have hct : c≤top := le_min hcu hhi
  have htU : top≤Upper a b-1 := min_le_left _ _
  have htR : top≤r*L a b/(a*b-r) := min_le_right _ _
  have hb:=hs.ordered₂
  have hsTop : Strict a b top := ⟨hs.first,hs.ordered₁,by omega,by omega⟩
  exact ⟨hct,hsTop,(small_deficit_plateau_interval0143 hsTop hr hE).mpr ⟨hlo.trans hct,htR⟩⟩

theorem small_deficit_grid_from_unchanged_rank_top0143 {a b c r : Nat} (hs : Strict a b c)
    (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (hTop : SpanAt a b (min (Upper a b-1) (r*L a b/(a*b-r)))) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hct,_,he⟩ := small_deficit_rank_plateau_endpoint0143 hs hr hE hc
  exact grid_on_smaller_critical_plateau hct (hc.trans he.symm) hTop

#print axioms small_deficit_plateau_interval0143
#print axioms small_deficit_rank_plateau_endpoint0143
#print axioms small_deficit_grid_from_unchanged_rank_top0143
end RectangularH3
