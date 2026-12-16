import WideFrames29

/-! One-column matrix tails. All counts come from actual tangent arms. -/
namespace RectangularH3.Wide29
open Split26
variable {a b c d t u r x y z R : ℕ}

theorem extraX (h : NatRealized a b c r x y z) (hu : x≤u) :
    NatRealized a b c r u y z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hu
  exact realized_nat_split a b c 0 r 0 x k y 0 z h (emptyC ..)

private theorem line (c : ℕ) : NatRealized 1 1 c 0 0 0 1 := by
  induction c with
  | zero => exact emptyC ..
  | succ c ih =>
    exact realized_nat_split 1 1 c 1 0 0 0 0 0 0 1 ih
      (route_sound small_realized SplitRoute25.Route.arm)

private theorem marked (c : ℕ) : NatRealized 1 1 c 1 0 0 0 := by
  cases c with
  | zero => exact emptyC ..
  | succ c =>
    rw [Nat.add_comm c 1]
    exact realized_nat_split 1 1 1 c 1 0 0 0 0 0 0
      (route_sound small_realized SplitRoute25.Route.owner) (line c)

private theorem rows (a c : ℕ) : NatRealized a 1 c 0 c 0 0 := by
  induction c with
  | zero => exact emptyC ..
  | succ c ih =>
    exact realized_nat_split a 1 c 1 0 0 c 1 0 0 0 ih
      (realized_ab (realized_bc (line a)))

private theorem entries (a c : ℕ) : NatRealized a 1 c 0 0 (a*c) 0 := by
  have k : NatRealized a 1 1 0 0 a 0 := by
    have h := pure_repeat (line 1) a
    rw [Nat.one_mul] at h
    exact realized_bc (realized_ab h)
  induction c with
  | zero => exact emptyC ..
  | succ c ih =>
    rw [Nat.mul_succ]
    exact realized_nat_split a 1 c 1 0 0 0 0 (a*c) a 0 ih k

private theorem vacant (a c x : ℕ) : NatRealized a 1 c 0 x (a*(c-x)) 0 := by
  by_cases hx : x≤c
  · have h := realized_nat_split a 1 x (c-x) 0 0 x 0 0 (a*(c-x)) 0
      (rows a x) (entries a (c-x))
    simpa only [Nat.add_sub_of_le hx,Nat.zero_add,Nat.add_zero] using h
  · rw [show c-x=0 by omega,Nat.mul_zero]
    exact extraX (rows a c) (by omega)

/-- Peel one true mark at a time. The remaining A-arms are inherited
from exactly those marks, leaving an (a−t)×(c−x−t) rectangle. -/
theorem matrix_tail (c x : ℕ) (ht : t≤a) :
    NatRealized a 1 c t x ((a-t)*(c-(x+t))) 0 := by
  induction t generalizing a x with
  | zero => exact vacant a c x
  | succ t ih =>
    obtain ⟨a,rfl⟩ : ∃ a', a=a'+1 := ⟨a-1,by omega⟩
    have g := ih (a:=a) (x+1) (by omega)
    have unit := extraX (marked c) (show 0≤x+t by omega)
    have h := realized_nat_split 1 c a 1 t 1 ((a-t)*(c-(x+1+t))) 0 0 0 x
      (realized_bc (realized_ab g)) (realized_bc (realized_ab unit))
    rw [show a+1-(t+1)=a-t by omega,show x+(t+1)=x+1+t by omega]
    exact realized_ab (realized_bc h)

/-- A piece has t marked owners, with one B-arm per outside label. -/
def Piece (a b c R t : ℕ) : Prop := NatRealized a b c t 0 (R-t) 0

theorem Piece.matrix (ht : t≤a) (hk : t+(a-t)*(c-t)≤R) : Piece a 1 c R t := by
  apply moreY (matrix_tail c 0 ht)
  simp only [Nat.zero_add]
  omega

theorem Piece.add (h : Piece a b c R t) (g : Piece a d c R u) (hr : t+u≤R) :
    Piece a (b+d) c R (t+u) := by
  unfold Piece at *
  apply realized_bc
  apply realized_nat_split a c b d t u 0 0 0 0 (R-(t+u))
  · rw [show R-(t+u)+u=R-t by omega]
    exact realized_bc h
  · rw [show R-(t+u)+t=R-u by omega]
    exact realized_bc g

theorem Piece.copies (h : Piece a 1 c R t) (k : ℕ) (hr : t*k≤R) :
    Piece a k c R (t*k) := by
  induction k with
  | zero => exact realized_bc (emptyC ..)
  | succ k ih =>
    rw [Nat.mul_succ] at hr ⊢
    exact (ih (by omega)).add h hr

/-- Upgrade unused labels to full owners by adjoining a zero-dimensional
B-summand. Only their actual B-arms were used on the first summand. -/
theorem Piece.close (h : Piece a b c R t) (hr : t≤R) : NatRealized a b c R 0 0 0 := by
  have k := realized_nat_split a c b 0 t (R-t) 0 0 0 0 0
    (by rw [Nat.zero_add]; exact realized_bc h) (emptyC ..)
  rw [Nat.add_sub_of_le hr] at k
  exact realized_bc k

#print axioms matrix_tail
#print axioms Piece.matrix
#print axioms Piece.add
#print axioms Piece.copies
#print axioms Piece.close
end RectangularH3.Wide29
