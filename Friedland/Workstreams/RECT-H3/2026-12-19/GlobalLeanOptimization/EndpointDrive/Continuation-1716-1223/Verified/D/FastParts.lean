import WordParity
namespace RectangularH3.QuotientBinary
open Binary (accum coeff checkRange checked)
open FastBinary (Tree)

def testTransposeRow (d : Data) (tr : Tree) (a b q : ℕ) : Bool :=
  checkRange (fun i => checkRange (fun j =>
    (tr.at q).testBit (j*a+i) == (d.proj.at q).testBit (i*b+j)) b) a

def fastPU (d : Data) (b db q t i : ℕ) : ℕ :=
  fastParity ((((d.proj.at q) >>> (i*b)) &&& (d.y >>> (t*b))) &&& (2^b-1)) db

def fastPV (d : Data) (tr : Tree) (a da q t j : ℕ) : ℕ :=
  fastParity ((((tr.at q) >>> (j*a)) &&& (d.x >>> (t*a))) &&& (2^a-1)) da

def testFastPartsRow (D : Reduced) (tr : Tree) (a b da db r q : ℕ) : Bool :=
  checkRange (fun t =>
    checkRange (fun i => fastPU D.d b db q t i == if (D.uc.at (q*r+t)).testBit i then 1 else 0) a &&
    checkRange (fun j => fastPV D.d tr a da q t j == if (D.vc.at (q*r+t)).testBit j then 1 else 0) b) r

theorem pu_eq_word (d : Data) {b db : ℕ} (hb : b≤2^db) (q t i : ℕ) :
    pu d b q t i = fastPU d b db q t i := by
  unfold fastPU pu
  rw [accum_masked_and _ _ _ _ hb]
  simp only [Nat.testBit_shiftRight,coeff]
  rfl

theorem pv_eq_word (d : Data) (tr : Tree) {a b da q : ℕ} (ha : a≤2^da)
    (ht : testTransposeRow d tr a b q=true) (t j : ℕ) (hj : j<b) :
    pv d a b q t j = fastPV d tr a da q t j := by
  unfold fastPV pv
  rw [accum_masked_and _ _ _ _ ha]
  apply accum_eq
  intro i hi
  have h : (tr.at q).testBit (j*a+i) = (d.proj.at q).testBit (i*b+j) :=
    eq_of_beq (checked (checked ht i hi) j hj)
  simp only [Nat.testBit_shiftRight,coeff,h]
  rfl

theorem checked_parts_fast {D : Reduced} {tr : Tree} {a b da db r q : ℕ}
    (ha : a≤2^da) (hb : b≤2^db) (ht : testTransposeRow D.d tr a b q=true)
    (hm : testFastPartsRow D tr a b da db r q=true) :
    checkPartsRow D a b r q=true := by
  apply FastBinary.checkRange_complete
  intro t ht'
  have h := checked hm t ht'
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨FastBinary.checkRange_complete (fun i hi => by
      rw [pu_eq_word _ hb]; exact checked h.1 i hi),
    FastBinary.checkRange_complete (fun j hj => by
      rw [pv_eq_word _ _ ha ht t j hj]; exact checked h.2 j hj)⟩

theorem fastest_grid {D : Reduced} {w tr : Tree} {a b c e da db r : ℕ}
    (hpos : 0 < a*b*c) (ha : a≤2^da) (hb : b≤2^db)
    (ho : checkOld D.d a b e r=true)
    (ht : ∀ q < e, testTransposeRow D.d tr a b q=true)
    (hp : ∀ q < e, testFastPartsRow D tr a b da db r q=true)
    (hc : ∀ q < e, checkCacheRow D w a b r q=true)
    (hf : ∀ q < e, checkFastRow D.d w c r q=true) :
    GridSpan a b c r := by
  apply cached_grid hpos ho (fun q hq => checked_parts_fast ha hb (ht q hq) (hp q hq)) hc hf

#print axioms fastest_grid
end RectangularH3.QuotientBinary
