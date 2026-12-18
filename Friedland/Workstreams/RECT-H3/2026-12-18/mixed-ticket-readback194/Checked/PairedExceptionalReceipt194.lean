import PairedTaggedClose188
import PairedCatalogAssemble190

/-! Mixed-ticket version of the catalog assembly. The third marks and
unmasked origins have exactly the same certified arithmetic as ordinary
receivers. Only the ordered middle rank and masked geometry stay local
to a seat, with no one-ticket assumption in this interface. -/
namespace RectangularH3.SmallWide.Paired186

open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Paired187
noncomputable section

variable {a b c r : ℕ} {M W T : Fin a → ℕ} {g : Fin a}
variable {R : (Σ i, Fin (M i)) ≃ Fin r} {next : Equiv.Perm (Fin a)}
variable {P : ∀ i, Fin (M i) → Fin a}

theorem paired_exceptional_receipt194
    (C : CatalogRawBands b M next W T)
    (labelVal : ∀ o (l : Fin (M o)), (lab R o l).val = C.start o + l.val)
    (hPaint : ∀ o (l : Fin (M o)), (P o l).val = C.paint o l.val)
    (nf : ∀ o, next o ≠ o) (hr : 0 < r)
    (size : ∀ o, b-M (next o) ≤ M o)
    (hthird : thirdDim M next g ≤ c)
    (hpos : 0 < c-thirdDim M next g)
    (D : ThirdReceipt c M next g)
    (hc : ∀ s, D.check C.start r (b-M g) s)
    (raw : Fin (c-thirdDim M next g) → List (Option ℕ))
    (rawCheck : ∀ s, (raw s).length = b-M g ∧
      ((raw s).zip (D.labels s)).all (C.checkCell g r) = true)
    (F : MidFrames b M)
    (A : Fin (c-thirdDim M next g) →
      Matrix (Fin (b-M g)) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ))
    (rows : (RawVar r b → ℂ) → Fin (c-thirdDim M next g) → Fin (b-M g) → Coords b)
    (rank : ∀ s, ∃ x : RawVar r b → ℂ, Function.Surjective (((A s).map (eval x)).mulVec))
    (project : ∀ x, ChartsAt R next F x → ∀ s j,
      vecMul (rows x s j) (middleChart R F x g) = ((A s).map (eval x)).col j)
    (rawRead : ∀ x s j l, C.tag g raw D.labels hr rawCheck s j=some l →
      rows x s j=middleRaw x l)
    (maskedOrigin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c), ChartsAt R next F x →
      ∀ s j, C.tag g raw D.labels hr rawCheck s j=none →
        box (axis g) (rows x s j) (z (D.mark hc s j)) ∈
          sameRaw R next (withSplitAddress R W T P) (middleRaw x) z) :
    Nonempty (PairedReceiptCertificate (b:=b) (c:=c) R next (withSplitAddress R W T P) g) := by
  refine paired_certificate_of_tagged_middle R next nf (withSplitAddress R W T P) F
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hthird)))
    (D.mark hc) (D.slot hpos) size (D.mark_exterior hc R labelVal) (D.mark_fits hc hpos)
    A rows rank project (C.tag g raw D.labels hr rawCheck) rawRead ?_ maskedOrigin
  intro x z hx s j l h
  exact C.zip_tangent R P labelVal hPaint g raw D.labels (D.mark hc) hr rawCheck
    (D.length_eq hc) (D.mark_readback hc) F x z hx s j h

#print axioms paired_exceptional_receipt194
end
end RectangularH3.SmallWide.Paired186
