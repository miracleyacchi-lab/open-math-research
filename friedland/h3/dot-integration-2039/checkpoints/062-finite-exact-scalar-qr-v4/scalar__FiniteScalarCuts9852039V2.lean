-- Candidate requires exact selected actual scalar module with
-- RectangularH3.Upper.Ridge.restrict673, RectangularH3.V24U2.exactTwo, RectangularH3.Upper.Ridge.pay700, RectangularH3.Upper.Ridge.screen705, RectangularH3.Upper.Ridge.charge705, plus accepted F.
import SelectedActualFiniteScalarCuts9852039
import FinitePortNarrow2039

/-! Bank-free final scalar part of original Root988.cuts985 lines203–218.
    Exact arithmetic only. The geometric producer of the SAME actual
    w,p and their high/low inequalities from failure of GridSpan is a
    separate indispensable input, not assumed or weakened. -/
open RectangularH3
namespace RectangularH3.DotFiniteNarrow2039

theorem reject_scalarCuts9852039 {l E c r j w p : ℕ}
    (hl : 0<l) (big : 2*l≤E) (lo : l<c) (price : c*E≤r*l)
    (hj : 2≤j) (pay : RectangularH3.Upper.Ridge.pay700 l E c j) (screen : RectangularH3.Upper.Ridge.screen705 l E c r j)
    (wp : w≤p) (pe : p≤E)
    (large : 2*j≤w →
      w≤l ∧
      1+r*w-c*p+(p-w)*(l-w)≤w*(E-p) ∧
      1+r*w-c*p+(j+1)*(l-w)*(p-w)≤p*(E-p))
    (small : w<2*j →
      1+r*w-c*p+RectangularH3.Upper.Ridge.charge705 l j w*(p-w)≤p*(E-p)) : False := by
  unfold RectangularH3.Upper.Ridge.pay700 at pay
  dsimp only at pay
  unfold RectangularH3.Upper.Ridge.screen705 at screen
  obtain ⟨_mass,hb,ha,hc,h98⟩ := pay
  by_cases high : 2*j≤w
  · obtain ⟨wl,s49,s50⟩ := large high
    have lim := RectangularH3.Upper.Ridge.restrict673 (k:=j+1) (t:=j+1) (D:=1+r*w-c*p)
      hl big lo price wl wp pe (by omega) le_rfl ha (by simpa using hb)
      (by simpa using hc) h98 (by omega) (fun _=>s49) (s50.trans (Nat.le_add_right _ _))
    omega
  · have short := (RectangularH3.V24U2.exactTwo (by omega : 0<c) (wp.trans pe)).mp
      (screen w (by omega)) p wp pe
    exact (not_lt_of_ge (small (by omega))) short

/-- Actual geometry only needs this precise scalar endpoint. A weak-B2 or
    alternative physical chart may establish it, but does not do so merely
    by existing or providing a rank bound on a different peak. -/
theorem grid_of_scalarCuts9852039 {a b c j : ℕ}
    (ha : 7≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c) (hj : 2≤j)
    (pay : RectangularH3.Upper.Ridge.pay700 (L a b) (deficit a b c) c j)
    (screen : RectangularH3.Upper.Ridge.screen705 (L a b) (deficit a b c) c (expected a b c) j)
    (geometry : ¬GridSpan a b c (expected a b c) → ∃ w p : ℕ,
      w≤p ∧ p≤deficit a b c ∧
      (2*j≤w → w≤L a b ∧
        1+expected a b c*w-c*p+(p-w)*(L a b-w)≤w*(deficit a b c-p) ∧
        1+expected a b c*w-c*p+(j+1)*(L a b-w)*(p-w)≤p*(deficit a b c-p)) ∧
      (w<2*j → 1+expected a b c*w-c*p+RectangularH3.Upper.Ridge.charge705 (L a b) j w*(p-w)
          ≤p*(deficit a b c-p))) : GridSpan a b c (expected a b c) := by
  classical
  by_contra bad
  have hl : 0<L a b := by unfold L;omega
  have price : c*deficit a b c≤expected a b c*L a b :=
    (Reduction980.volume (a:=a) (b:=b) (c:=c) (by omega) ab (by omega)).2.1
  obtain ⟨w,p,wp,pe,large,small⟩ := geometry bad
  exact reject_scalarCuts9852039 hl big (by omega) price hj pay screen wp pe large small

#print axioms reject_scalarCuts9852039
#print axioms grid_of_scalarCuts9852039
end RectangularH3.DotFiniteNarrow2039
