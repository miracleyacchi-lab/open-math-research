import CachedReduced
import PackedDigit
namespace RectangularH3.QuotientBinary
open Binary (accum coeff checkRange checked)
open FastBinary (Tree)

theorem digit_accum (f : ℕ → ℕ) (n W k : ℕ) :
    digit (accum f n) W k = accum (fun i => digit (f i) W k) n := by
  induction n with
  | zero => simp [accum,digit]
  | succ n ih => simp only [accum,digit_xor,ih]

def packedFull (d : Data) (w : Tree) (W c r q : ℕ) := accum
  (fun t => spread W d.z c (t*c) * w.at (q*r+t)) r

def testPacked (d : Data) (w : Tree) (target : ℕ → ℕ) (W c r q : ℕ) : Bool :=
  (packedFull d w W c r q == target q) &&
  checkRange (fun t => decide (w.at (q*r+t) < 2^W)) r &&
  checkRange (fun k => digit (target q) W k == 2^(q*c+k)) c

theorem packed_fast_ok {d : Data} {w : Tree} {target : ℕ → ℕ} {W c r q : ℕ}
    (h : testPacked d w target W c r q=true) : checkFastRow d w c r q=true := by
  unfold testPacked at h
  simp only [Bool.and_eq_true] at h
  unfold checkFastRow
  apply FastBinary.checkRange_complete
  intro k hk
  have he : packedFull d w W c r q=target q := eq_of_beq h.1.1
  have hr : fastRow d w c r q k = digit (packedFull d w W c r q) W k := by
    rw [packedFull,digit_accum]
    unfold fastRow
    apply accum_eq
    intro t ht
    exact (digit_spread_mul (of_decide_eq_true (checked h.1.2 t ht)) hk).symm
  rw [hr,he]
  exact checked h.2 k hk

#print axioms packed_fast_ok
end RectangularH3.QuotientBinary
