import ReducedSound
import ReducedPartsRows

namespace RectangularH3.QuotientBinary
open Binary (accum checkRange checked coeff)
open FastBinary (Tree)

def cacheBlock (D : Reduced) (a b r q t : ℕ) : ℕ :=
  (accum (fun i => if (D.uc.at (q*r+t)).testBit i then D.d.u.at (t*a+i) else 0) a) ^^^
  (accum (fun j => if (D.vc.at (q*r+t)).testBit j then D.d.v.at (t*b+j) else 0) b)

def checkCacheRow (D : Reduced) (w : Tree) (a b r q : ℕ) : Bool :=
  checkRange (fun t => cacheBlock D a b r q t == w.at (q*r+t)) r

def fastRow (d : Data) (w : Tree) (c r q k : ℕ) : ℕ :=
  accum (fun t => if coeff d.z c t k then w.at (q*r+t) else 0) r

def checkFastRow (d : Data) (w : Tree) (c r q : ℕ) : Bool :=
  checkRange (fun k => fastRow d w c r q k == 2^(q*c+k)) c

theorem accum_eq {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i=g i) :
    accum f n=accum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accum,accum,ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self n)]

theorem reduced_eq_fast {D : Reduced} {w : Tree} {a b c r q k : ℕ}
    (h : checkCacheRow D w a b r q=true) :
    reducedRow D a b c r q k = fastRow D.d w c r q k := by
  apply accum_eq
  intro t ht
  have hz : cacheBlock D a b r q t=w.at (q*r+t) := eq_of_beq (checked h t ht)
  change (if coeff D.d.z c t k then cacheBlock D a b r q t else 0) =
    (if coeff D.d.z c t k then w.at (q*r+t) else 0)
  rw [hz]

theorem cached_grid {D : Reduced} {w : Tree} {a b c e r : ℕ} (hpos : 0<a*b*c)
    (ho : checkOld D.d a b e r=true)
    (hp : ∀ q < e, checkPartsRow D a b r q=true)
    (hc : ∀ q < e, checkCacheRow D w a b r q=true)
    (hf : ∀ q < e, checkFastRow D.d w c r q=true) :
    GridSpan a b c r := by
  apply reduced_grid hpos ho (assembleParts hp)
  unfold checkReduced
  apply FastBinary.checkRange_complete
  intro q hq
  apply FastBinary.checkRange_complete
  intro k hk
  rw [reduced_eq_fast (hc q hq)]
  exact checked (hf q hq) k hk

theorem check_zero (p : ℕ → Bool) : ∀ i < 0, p i=true := by omega

theorem check_step {p : ℕ → Bool} {n : ℕ} (h : ∀ i < n, p i=true)
    (hn : p n=true) : ∀ i < n+1, p i=true := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · exact h i hlt
  · exact hn

#print axioms cached_grid
end RectangularH3.QuotientBinary
