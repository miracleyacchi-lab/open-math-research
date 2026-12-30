import StarAA1321
import MiddleAA1311
import HeightAA1316
import WidthAA1313
import BridgeAA1318
namespace RectangularH3.SmallW.Raw
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 150000
variable {a b c d:ℕ}

/-- The large-b part of V24 §§7.54–55 together with extensions of
the integer ranges, restricted to the square inequality of tail1075. -/
def band1324 (a b E d:ℕ):Prop:=
  (a=5 ∧ 98≤b ∧ 5*d≤4*b+8) ∨
  (a=6 ∧ ((71≤b ∧ d≤b+2) ∨ (501≤b ∧ 20*d≤21*L a b) ∨
      (25000≤b ∧ 10000*E≤21688*L a b))) ∨
  (a=7 ∧ ((96≤b ∧ d≤b+3) ∨ (501≤b ∧ 50*E≤129*b))) ∨
  (8≤a ∧ 57≤b ∧ L a b≤3*d ∧ 4*d≤5*L a b ∧ (a≤13 ∨ E≤3*b))

theorem grid1324 (st:Strict a b c) (edge:L a b<c)
    (eq:deficit a b c=L a b+d) (sq:deficit a b c<d*d)
    (hit:band1324 a b (deficit a b c) d):GridSpan a b c (expected a b c):=by
  have large:501≤b → 15≤d:=by
    intro hb
    by_contra! small
    have:=Nat.mul_le_mul (show d≤14 by omega) (show d≤14 by omega)
    unfold L at eq
    omega
  rcases hit with ⟨rfl,hb,hi⟩|⟨rfl,⟨hb,up⟩|⟨hb,up⟩|⟨hb,up⟩⟩|
    ⟨rfl,⟨hb,up⟩|⟨hb,up⟩⟩|⟨ha,hb,lo,hi,short|cap⟩
  · exact five98 st eq hb (.inr (.inr sq)) hi
  · exact sixMiddle st eq sq hb up
  · exact sixComplete55 st eq hb (large hb) up
  · exact sixLarge1316 st hb eq (large (by omega)) up
  · exact sevenMiddle st eq sq hb up
  · by_cases x:d≤b+3
    · exact sevenMiddle st eq sq (by omega) x
    exact sevenAbove st edge eq hb (by unfold L;omega) up
  · exact Reduction980.eightThirteen55 st ha short hb edge eq lo hi
  exact Reduction980.upper55U2 st ha hb edge eq lo hi cap

theorem section754 (st:Strict a b c) (edge:L a b<c)
    (eq:deficit a b c=L a b+d) (sq:deficit a b c<d*d) (hb:501≤b)
    (hit:(a=5 ∧ 5*d≤4*b+8) ∨ (a=6 ∧ 20*d≤21*L a b) ∨ (a=7 ∧ 4*d≤5*L a b)):
    GridSpan a b c (expected a b c):=by
  apply grid1324 st edge eq sq
  unfold band1324 L
  unfold L at hit eq
  omega
#print axioms grid1324
#print axioms section754
end RectangularH3.SmallW.Raw
