import WideMatrixTail30

/-! Peel r true marked singleton B-slices in one step. All p=y+r
external arms on the pure complement come from y previous B-arms
and the r true owners; the owners are not supplied twice. -/
namespace RectangularH3.Middle35
open Split26

theorem marked_layer {a m w r y z : ℕ} (ha : 1≤a)
    (hy : y+r=(a-1)*(w-1)+1)
    (g : NatRealized a m w 0 0 (y+r) z) :
    NatRealized a (r+m) w r 0 y z := by
  have H : Wide29.Piece a 1 w (y+r) 1 :=
    Wide29.Piece.matrix ha (by omega)
  have F := H.copies r (by rw [Nat.one_mul];omega)
  rw [Nat.one_mul] at F
  unfold Wide29.Piece at F
  rw [Nat.add_sub_cancel] at F
  apply realized_bc
  have J := realized_nat_split a w r m r 0 0 0 0 z y
    (by rw [Nat.add_zero];exact realized_bc F) (realized_bc g)
  rw [Nat.zero_add z] at J
  exact J

#print axioms marked_layer
end RectangularH3.Middle35
