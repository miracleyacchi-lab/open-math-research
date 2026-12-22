import FirstAxis556Data2113
namespace RectangularH3.FirstAxis556
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

def check (i : ℕ) : Bool :=
  if h : i < 150 then SparseTangentPacked2033.checkRow 5 5 6 11 X Y Z W Q ⟨i,h⟩ else false

def rows (s k : ℕ) := verifyRange (fun i => check (s+i)) k

theorem rowAt {s k : ℕ} {i : Fin 150} (h : rows s k = true) (hs : s ≤ i.val)
    (he : i.val < s+k) : SparseTangentPacked2033.checkRow 5 5 6 11 X Y Z W Q i = true := by
  have hv := verifyRange_at (P := fun v => check (s+v)) h (i:=i.val-s) (by omega)
  rw [Nat.add_sub_of_le hs] at hv
  unfold check at hv
  rw [dif_pos i.isLt] at hv
  exact hv
end RectangularH3.FirstAxis556
