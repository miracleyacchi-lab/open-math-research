import ReducedSound

/-! Factor the reusable (q,t) arm coefficient from each third-coordinate
test. The supplied bit words are independently certified, not trusted. -/
namespace RectangularH3.QuotientBinary
open Binary (accum checkRange checked coeff)
open FastBinary (Tree checkRange_complete)

def mixedWord (D : Reduced) (a b r q t : Nat) : Nat :=
  (accum (fun i => if (D.uc.at (q*r+t)).testBit i then D.d.u.at (t*a+i) else 0) a) ^^^
  (accum (fun j => if (D.vc.at (q*r+t)).testBit j then D.d.v.at (t*b+j) else 0) b)

def checkMix (D : Reduced) (M : Tree) (a b e r : Nat) : Bool :=
  checkRange (fun q => checkRange (fun t => mixedWord D a b r q t == M.at (q*r+t)) r) e

def wordRow (D : Reduced) (M : Tree) (c r q k : Nat) : Nat :=
  accum (fun t => if coeff D.d.z c t k then M.at (q*r+t) else 0) r

def checkWordRows (D : Reduced) (M : Tree) (c e r : Nat) : Bool :=
  checkRange (fun q => checkRange (fun k => wordRow D M c r q k == 2^(q*c+k)) c) e

private theorem accum_congr_on {f g : Nat → Nat} (n : Nat)
    (h : ∀ i, i<n → f i=g i) : accum f n=accum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [accum, h n (Nat.lt_succ_self n)]
    rw [ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n)))]

theorem wordRow_eq_reduced {D : Reduced} {M : Tree} {a b c e r q k : Nat}
    (h : checkMix D M a b e r = true) (hq : q<e) :
    wordRow D M c r q k = reducedRow D a b c r q k := by
  unfold wordRow reducedRow
  apply accum_congr_on
  intro t ht
  have he := eq_of_beq (checked (checked h q hq) t ht)
  rw [← he]
  rfl

theorem checkReduced_of_words {D : Reduced} {M : Tree} {a b c e r : Nat}
    (h : checkMix D M a b e r = true)
    (hw : checkWordRows D M c e r = true) :
    checkReduced D a b c e r = true := by
  apply checkRange_complete
  intro q hq
  apply checkRange_complete
  intro k hk
  rw [← wordRow_eq_reduced (c:=c) (k:=k) h hq]
  exact checked (checked hw q hq) k hk

theorem grid_of_factored_mix {D : Reduced} {M : Tree} {a b c e r : Nat}
    (hsize : 0<a*b*c)
    (hO : checkOld D.d a b e r = true) (hP : checkParts D a b e r = true)
    (hM : checkMix D M a b e r = true)
    (hW : checkWordRows D M c e r = true) : GridSpan a b c r :=
  reduced_grid hsize hO hP (checkReduced_of_words hM hW)

#print axioms grid_of_factored_mix
end RectangularH3.QuotientBinary

