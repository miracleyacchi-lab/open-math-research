import ClaudeR1315
import JoinedClaudeC
import BoxAA1317
import BlockZSeven
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- R reduced to `after1324 S` with no hypothesis: g01 is now proven
(ClaudeG01, transferred in JoinedClaudeB). -/
theorem r1324closed : secondPort1113 (after1267 S) ↔ secondPort1113 (after1324 S) :=
  r1324 g01

/-- Ranges already proven in the U2 package but not yet removed from the
scope: V24 §§7.54–7.55 (StarAA1321, MiddleAA1311, WidthAA1312,
HeightAA1316, SharedBB, BoxAA1317, BlockZSeven), ThirdV.third57 and
SmallWClipped.integrated.  Here `E = deficit a b c`, `d = E - L a b`. -/
def band1325 (a b c:ℕ) : Prop :=
  L a b<c ∧
  ((a=5 ∧ 98≤b ∧ deficit a b c<(deficit a b c-L a b)*(deficit a b c-L a b) ∧
      5*(deficit a b c-L a b)≤4*b+8) ∨
   (a=6 ∧ 71≤b ∧ deficit a b c<(deficit a b c-L a b)*(deficit a b c-L a b) ∧
      deficit a b c-L a b≤b+2) ∨
   (a=6 ∧ 501≤b ∧ 15≤deficit a b c-L a b ∧ 20*(deficit a b c-L a b)≤21*L a b) ∨
   (a=6 ∧ 25000≤b ∧ 15≤deficit a b c-L a b ∧ 10000*deficit a b c≤21688*L a b) ∨
   (a=7 ∧ 96≤b ∧ deficit a b c<(deficit a b c-L a b)*(deficit a b c-L a b) ∧
      deficit a b c-L a b≤b+3) ∨
   (a=7 ∧ 501≤b ∧ L a b≤deficit a b c-L a b+1 ∧ 50*deficit a b c≤129*b) ∨
   (8≤a ∧ 57≤b ∧ L a b≤3*(deficit a b c-L a b) ∧ 4*(deficit a b c-L a b)≤5*L a b ∧
      deficit a b c≤3*b) ∨
   (12≤a ∧ 57≤b ∧ L a b≤3*(deficit a b c-L a b) ∧ deficit a b c≤3*b) ∨
   (8≤a ∧ a≤11 ∧ 57≤b ∧ 4*L a b≤3*deficit a b c ∧ deficit a b c≤3*b ∧
      (a=8 → 3*deficit a b c≤a*b)))

theorem grid1325 {a b c:ℕ} (st:Strict a b c) (h:band1325 a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨edge,h⟩:=h
  have L6:6≤L a b:=by have:=st.1; unfold L; omega
  rcases h with ⟨rfl,hb,sq,hi⟩|⟨rfl,hb,sq,hi⟩|⟨rfl,hb,lo,hi⟩|⟨rfl,hb,lo,hi⟩|
      ⟨rfl,hb,sq,hi⟩|⟨rfl,hb,lo,hi⟩|⟨ha,hb,lo,hi,cap⟩|⟨ha,hb,lo,cap⟩|⟨ha,aa,hb,lo,cap,e8⟩
  · have dp:0<deficit 5 b c-L 5 b:=by
      rcases Nat.eq_zero_or_pos (deficit 5 b c-L 5 b) with z|z
      · rw [z] at sq; omega
      exact z
    exact SmallW.Raw.five98 st (Nat.add_sub_of_le (by omega)).symm hb (.inr (.inr sq)) hi
  · have dp:0<deficit 6 b c-L 6 b:=by
      rcases Nat.eq_zero_or_pos (deficit 6 b c-L 6 b) with z|z
      · rw [z] at sq; omega
      exact z
    exact SmallW.Raw.sixMiddle st (Nat.add_sub_of_le (by omega)).symm sq hb hi
  · exact SmallW.Raw.sixComplete55 st (Nat.add_sub_of_le (by omega)).symm hb lo hi
  · have eq:deficit 6 b c=L 6 b+(deficit 6 b c-L 6 b):=(Nat.add_sub_of_le (by omega)).symm
    by_cases w:20*(deficit 6 b c-L 6 b)≤21*L 6 b
    · exact SmallW.Raw.sixComplete55 st eq (by omega) lo w
    exact SmallW.Raw.sixLarge1316 st hb eq lo hi
  · have dp:0<deficit 7 b c-L 7 b:=by
      rcases Nat.eq_zero_or_pos (deficit 7 b c-L 7 b) with z|z
      · rw [z] at sq; omega
      exact z
    exact SmallW.Raw.sevenMiddle st (Nat.add_sub_of_le (by omega)).symm sq hb hi
  · have eq:deficit 7 b c=L 7 b+(deficit 7 b c-L 7 b):=(Nat.add_sub_of_le (by omega)).symm
    by_cases x:3*(deficit 7 b c-L 7 b)<4*L 7 b
    · exact SmallW.Raw.SharedBB.allSevenExtra st hb eq lo x
    have line:L 7 b=b+5:=by unfold L;omega
    exact BlockZ.sevenZ st (by omega) edge (by omega) hi
  · exact Reduction980.upper55U2 st ha hb edge (Nat.add_sub_of_le (by omega)).symm lo hi cap
  · exact ThirdV.third57 st ha hb edge (Nat.add_sub_of_le (by omega)).symm cap lo
  · exact SmallWClipped.integrated st ha aa hb edge lo cap e8

def after1325 (S:Scope) : Scope := rest1160 band1325 (after1324 S)

/-- R is equivalent to the port on `after1325 S`, with no hypothesis. -/
theorem r1325 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1325 S) :=
  r1324closed.trans (portRest (fun st p _=>grid1325 st p))

#print axioms r1324closed
#print axioms grid1325
#print axioms r1325
end RectangularH3.ClaudeU2
