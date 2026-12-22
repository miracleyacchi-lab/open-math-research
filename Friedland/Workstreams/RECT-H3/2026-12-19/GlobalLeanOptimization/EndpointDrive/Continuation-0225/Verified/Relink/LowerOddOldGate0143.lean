import LowerOddRank0143
import PencilOddGate2320
namespace RectangularH3.Backwards107
open ShortPencil.Wide

/-- Where m reaches h(h−1), the old swapped OddPencil takes over exactly. -/
theorem odd_lower_old_gate0143 {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m)
    (hab : 2*h+1≤2*m+1) :
    OddGate2320 (2*h+1) (2*m+2*h) (2*m+1)
      (expected (2*h+1) (2*m+1) (2*m+2*h)) := by
  let a:=2*h+1
  let b:=2*m+1
  let c:=2*m+2*h
  let r:=a*m+(h+1)
  rw [EarlyTransport46.LowerOdd0143.expected_odd_even_boundary0143 hh]
  change OddGate2320 a c b r
  refine ⟨by dsimp [a,c];omega, by dsimp [b];omega,a,h+1,
    by dsimp [a];omega,by dsimp [a];omega,le_rfl,?_,?_,by dsimp [a];omega,?_⟩
  · rw [show b/2=m by dsimp [b]; omega]
    dsimp [r]
    rw [Nat.mul_comm m a]
  · have hL : (L a c:ℤ)=(a:ℤ)+c-2 := by
      unfold L
      push_cast [Nat.cast_sub (show 2≤a+c by dsimp [a,c];omega)]
      rfl
    apply Int.ofNat_le.mp
    push_cast
    rw [hL]
    dsimp [a,c,r]
    nlinarith
  · rw [show a-(h+1)=h by dsimp [a];omega,
        show c-(h+1)=2*m+(h-1) by dsimp [c];omega,
        show r-(h+1)=a*m by dsimp [r];omega,
        Nat.mul_add,show h*(2*m)=(2*h)*m by ring]
    dsimp [a]
    rw [Nat.add_mul,Nat.one_mul]
    omega

#print axioms odd_lower_old_gate0143
end RectangularH3.Backwards107
