import SmallDeficitCanonical0225
import Mathlib.Tactic.Ring
namespace RectangularH3.Backwards107
open scoped Nat

/-- Any true right endpoint of a plateau meeting the short-third-edge
region is still in the early leaf. The stronger bound L+1 is enough
for applying the *original* cut recovery at a preceding width. -/
theorem width_short_top_bound1520 {a b c : ℕ} (hs : Strict a b c)
    (hc : c≤L a b) :
    smallRankHigh0225 a b (expected a b c)≤L a b+1 := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hD : a+b+c-2=L a b+c := by unfold L;omega
  have hL : 0<L a b := by unfold L;omega
  let u := (a*b+1)/2
  have hrU : expected a b c≤u := by
    unfold expected
    rw [hD]
    apply (_root_.ceilDiv_le_iff_le_mul (by omega : 0<L a b+c)).2
    calc
      a*b*c ≤ (2*u)*c := Nat.mul_le_mul_right _ (by dsimp[u];omega)
      _ = (2*c)*u := by ring
      _ ≤ (L a b+c)*u := Nat.mul_le_mul_right _ (by omega)
  let r:=expected a b c
  let E:=a*b-r
  have hrlt : r<a*b := (strict_rank_range0143 hs).2
  have hpos : 0<E := by dsimp[E];omega
  have hProd : a*b=(a-2)*(b-2)+2*(a-2)+2*(b-2)+4 := by
    calc
      a*b=((a-2)+2)*((b-2)+2) := by rw [Nat.sub_add_cancel (by omega : 2≤a),Nat.sub_add_cancel (by omega : 2≤b)]
      _ = _ := by ring
  have hProdMin : 4≤(a-2)*(b-2) :=
    Nat.mul_le_mul (by omega : 2≤a-2) (by omega : 2≤b-2)
  have hAB : 2*L a b+1≤a*b := by unfold L; omega
  have hRU : 2*r≤a*b+1 := by dsimp[r,u] at hrU ⊢;omega
  have hEr : r≤E+1 := by dsimp[E];omega
  have hEL : L a b≤E := by dsimp[E];omega
  have hMul : E*(smallRankHigh0225 a b r)≤r*L a b := by
    apply (Nat.mul_le_mul_left E (min_le_right (Upper a b-1) (r*L a b/E))).trans
    exact Nat.mul_div_le _ _
  have hUpper : r*L a b≤E*(L a b+1) := by
    calc
      r*L a b≤(E+1)*L a b := Nat.mul_le_mul_right _ hEr
      _=E*L a b+L a b := by ring
      _≤E*L a b+E := by omega
      _=E*(L a b+1) := by ring
  by_contra! hBad
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hBad hpos)) (hMul.trans hUpper)

#print axioms width_short_top_bound1520
end RectangularH3.Backwards107
