import U2G148
namespace RectangularH3.U2Jan.Trim
open Binary
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 4000000

/-- Select just the listed equations. Any sequence of indices may be supplied. -/
def ordered (h w seed : Nat) (v : Nat → Nat) :=
  pack w (fun i => v (row 32 i seed % h)) w

def drop (w z p : Nat) := (step w w z p 0) >>> w

def run (w : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, z =>
    let p := w-(n+1)
    if z.testBit p then run w n (drop w z p) else false

def test (h w seed : Nat) (v : Nat → Nat) := run w w (ordered h w seed v)

theorem cut (w z p i j : Nat) :
    rc w (drop w z p) i j = rc w (step w w z p 0) (i+1) j := by
  simp only [rc,drop,Nat.testBit_shiftRight,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm]

theorem zeroed {w z p n : Nat} (hw : n+1≤w) (hp : p=w-(n+1))
    (ok : z.testBit p=true)
    (prev : ∀ i, i<n+1 → ∀ j, j<p → rc w z i j=false) :
    ∀ i, i<n → ∀ j, j<p+1 → rc w (drop w z p) i j=false := by
  intro i hi j hj
  rw [cut,entry147 (by omega : i+1<w) (by omega : j<w)]
  rcases Nat.eq_or_lt_of_le (show j≤p by omega) with eq|lt
  · subst j
    have t : rc w z 0 p=true := by simpa only [rc,Nat.zero_mul,Nat.zero_add] using ok
    rw [t,Bool.and_true,Bool.xor_self]
  rw [prev _ (by omega) _ lt,prev _ (by omega) _ lt,Bool.and_false]
  rfl
#print axioms zeroed
end RectangularH3.U2Jan.Trim
