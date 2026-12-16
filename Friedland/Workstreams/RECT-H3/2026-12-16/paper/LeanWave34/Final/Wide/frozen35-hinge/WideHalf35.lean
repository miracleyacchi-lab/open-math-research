import WideHalfBases35
import WidePureTail31

/-! A two-coordinate inductive hinge. All complementary arms below are
inherited from the corresponding marked labels of an actual split. -/
namespace RectangularH3.Wide29.Pencil35
open Split26
variable {a b c d r s x y z u v : ℕ}

theorem split_first (h : NatRealized a b c r (x+s) y z)
    (g : NatRealized d b c s (x+r) u v) :
    NatRealized (a+d) b c (r+s) x (y+u) (z+v) :=
  realized_ab (realized_bc (realized_nat_split b c a d r s y u z v x
    (realized_bc (realized_ab h)) (realized_bc (realized_ab g))))

theorem two_border (d : ℕ) : NatRealized 2 2 d 0 d 0 2 := by
  induction d with
  | zero => exact emptyC ..
  | succ d ih =>
    exact realized_nat_split 2 2 d 1 0 0 d 1 0 0 2 ih
      (realized_ab (pure_one (by decide)))

theorem offset_border (d : ℕ) : NatRealized 2 2 (d+1) 0 d 1 2 :=
  realized_nat_split 2 2 d 1 0 0 d 0 0 1 2 (two_border d) (pure_one (by decide))

theorem head (j : ℕ) : NatRealized (4+j) 2 2 2 0 1 (1+j) := by
  have h : NatRealized 4 2 2 2 0 1 1 :=
    realized_ab (route_sound small_realized headSeed)
  have g : NatRealized j 2 2 0 2 0 j :=
    realized_ab (realized_bc (realized_ab (two_border j)))
  exact split_first (x:=0) (s:=0) (r:=2) h g

theorem step {n : ℕ} (hn : 4≤n) (h : NatRealized n 2 n (n-1) 0 n 0) :
    NatRealized (n+2) 2 (n+2) (n+2-1) 0 (n+2) 0 := by
  have g := offset_border (n-1)
  rw [show n-1+1=n by omega] at g
  have H : NatRealized (n+2) 2 n (n-1) 0 (n+1) 2 :=
    split_first (x:=0) (s:=0) (r:=n-1) h (by rw [Nat.zero_add];exact g)
  have G := head (n-2)
  rw [show 4+(n-2)=n+2 by omega,show 1+(n-2)=n-1 by omega] at G
  have J := realized_nat_split (n+2) 2 n 2 (n-1) 2 0 0 (n+1) 1 0 H
    (by rw [Nat.zero_add];exact G)
  rw [show n-1+2=n+2-1 by omega] at J
  exact J

theorem even_hinge (k : ℕ) :
    NatRealized (4+2*k) 2 (4+2*k) (4+2*k-1) 0 (4+2*k) 0 := by
  induction k with
  | zero => exact route_sound small_realized baseSeed
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact step (by omega) ih

#print axioms split_first
#print axioms even_hinge
end RectangularH3.Wide29.Pencil35
