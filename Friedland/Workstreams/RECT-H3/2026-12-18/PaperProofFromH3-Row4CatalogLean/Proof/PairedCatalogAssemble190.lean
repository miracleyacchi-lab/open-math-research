import PairedCatalogAdapters189
import PairedCatalogDecoder189
import PairedCatalogRaw189
import PairedThirdBridge188

/-! Dimension-independent assembly for ordinary and single-bank receipts.
Rank, row tags, ordered third labels, and the actual physical rows are
all read back on the same configuration. The remaining finite checks
are on labels, frame shapes and cutoffs, not evaluated rank matrices. -/
namespace RectangularH3.SmallWide.Paired186

open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Paired187
noncomputable section

variable {a b c r : ℕ} {M W T : Fin a → ℕ} {g : Fin a}
variable {R : (Σ i, Fin (M i)) ≃ Fin r} {next : Equiv.Perm (Fin a)}
variable {F : MidFrames b M} {P : ∀ i, Fin (M i) → Fin a}

private theorem catalog_cap_of_cutoff (B : CatalogBank R next F g)
    (h : B.spec.cutoff = W B.donor) :
    M B.donor - (b-M (next B.donor)) ≤ W B.donor := h ▸ B.ok.cutoff_lo

/-- The bank's single masked ticket has one tail evaluation index.
The lower bound on every surviving free index is a finite list check.
The same aligned frame is used both in Rank and in the physical lift. -/
structure CatalogMaskTrace (B : CatalogBank R next F g)
    (W T : Fin a → ℕ) (P : ∀ i, Fin (M i) → Fin a) where
  room : b-M (next B.donor) ≤ M B.donor
  fit : W B.donor + T B.donor ≤ M B.donor
  cutoff : B.spec.cutoff = W B.donor
  frame_eq : B.frame = catalogBankTailFrame B.donor room fit (catalog_cap_of_cutoff B cutoff)
  tail_cap : T B.donor ≤ M B.donor - (b-M (next B.donor))
  donor_eq : (frozenLabels B.ok).donor = lab R B.donor
  successor_eq : (frozenLabels B.ok).successor = lab R (next B.donor)
  tailIndex : Fin (T B.donor)
  survives : ∀ k, tailIndex.val ≤ (survivorsEmb B.ok k).val
  paints : P B.donor (tailEval (catalogBankBand B.donor room fit
    (catalog_cap_of_cutoff B cutoff)) tailIndex) = g

theorem CatalogMaskTrace.origin {B : CatalogBank R next F g}
    (K : CatalogMaskTrace B W T P) (start : Fin a → ℕ)
    (labelVal : ∀ o (l : Fin (M o)), (lab R o l).val = start o + l.val)
    (x : RawVar r b → ℂ) (z : ListOf r c) (hx : ChartsAt R next F x)
    (j : Fin (b-M g)) (k : Fin B.spec.survivors.length)
    (ord : B.order.symm j = .inl (.inr k)) (e : Fin r)
    (hev : e.val = start B.donor + W B.donor + K.tailIndex.val) :
    box (axis g) (B.row x j) (z e) ∈ sameRaw R next (withSplitAddress R W T P) (middleRaw x) z := by
  let band : TailBand b M next W T := catalogBankBand B.donor K.room K.fit
    (catalog_cap_of_cutoff B K.cutoff)
  have hframe : TailAligned band B.frame := by
    rw [K.frame_eq]
    exact catalogBankTailFrame_aligned B.donor K.room K.fit (catalog_cap_of_cutoff B K.cutoff)
  unfold CatalogBank.row
  rw [ord,K.cutoff]
  exact catalog_combo_origin R P start labelVal F g band K.tail_cap
    (frozenLabels B.ok) K.donor_eq K.successor_eq (F (next B.donor)) rfl
    B.frame hframe (unitsEmb B.ok) (survivorsEmb B.ok)
    x z hx e k K.tailIndex (K.survives k) hev K.paints

/-- Produce the survivor bounds directly from the stored integer
list. No evaluation of a polynomial row or inverse frame is involved. -/
theorem catalog_survivors_ge (B : CatalogBank R next F g) (t : ℕ)
    (check : B.spec.survivors.all (fun u => decide (t ≤ u)) = true)
    (k : Fin B.spec.survivors.length) : t ≤ (survivorsEmb B.ok k).val := by
  change t ≤ B.spec.survivors[k.val]
  exact of_decide_eq_true (List.all_eq_true.mp check _ (List.getElem_mem k.isLt))

/-- The actual third slot is read entirely in forward physical order.
This avoids reducing the inverse of the bank permutation in a proof. -/
theorem catalog_third_of_forward {I J : Type*}
    (B : CatalogMiddle R next F g I J (Fin (c-thirdDim M next g)))
    (D : ThirdReceipt c M next g) {start : Fin a → ℕ}
    (hc : ∀ s, D.check start r (b-M g) s)
    (masked : ∀ i : J, CatalogMaskTrace (B.bank i) W T P)
    (check : ∀ s i, B.decode s = .inr i →
      ∀ k : Fin (B.bank i).spec.survivors.length,
        (D.labels s)[((B.bank i).order (.inl (.inr k))).val]! =
          start (B.bank i).donor + W (B.bank i).donor + (masked i).tailIndex.val)
    (s : Fin (c-thirdDim M next g)) (j : Fin (b-M g))
    (i : J) (hi : B.decode s = .inr i) (k : Fin (B.bank i).spec.survivors.length)
    (hk : (B.bank i).order.symm j = .inl (.inr k)) :
    (D.mark hc s j).val =
      start (B.bank i).donor + W (B.bank i).donor + (masked i).tailIndex.val := by
  have h := check s i hi k
  rw [← hk, Equiv.apply_symm_apply] at h
  exact (D.mark_readback hc s j).trans h

/-- Finite arithmetic and the ordered receipt checks suffice for the
entire actual tangent certificate of a receiver. This statement never
takes middle or third rank as an extra field. -/
theorem catalog_receiver_from_receipt {I J : Type*}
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
    (B : CatalogMiddle R next F g I J (Fin (c-thirdDim M next g)))
    (tagAgree : ∀ s j, C.tag g raw D.labels hr rawCheck s j = B.tag s j)
    (masked : ∀ i : J, CatalogMaskTrace (B.bank i) W T P)
    (markEval : ∀ s j i, B.decode s = .inr i →
      ∀ k : Fin (B.bank i).spec.survivors.length,
        (B.bank i).order.symm j = .inl (.inr k) →
        (D.mark hc s j).val = C.start (B.bank i).donor + W (B.bank i).donor
          + (masked i).tailIndex.val) :
    Nonempty (PairedReceiptCertificate (b:=b) (c:=c) R next
      (withSplitAddress R W T P) g) := by
  refine catalog_certificate B nf _ (finSumFinEquiv.trans
      (finCongr (Nat.add_sub_of_le hthird))) (D.mark hc) (D.slot hpos) size
    (D.mark_exterior hc R labelVal) (D.mark_fits hc hpos)
    (C.tag g raw D.labels hr rawCheck) tagAgree ?_ ?_
  · intro x z hx s j l hl
    exact C.zip_tangent R P labelVal hPaint g raw D.labels (D.mark hc) hr rawCheck
      (D.length_eq hc) (D.mark_readback hc) F x z hx s j hl
  · intro x z hx s j i hi k hk
    exact (masked i).origin C.start labelVal x z hx j k hk (D.mark hc s j)
      (markEval s j i hi k hk)

/-- Final grid with one raw configuration for all receivers. -/
theorem catalog_grid_of_receivers
    (h : ∀ i, Nonempty (PairedReceiptCertificate (b:=b) (c:=c)
      R next (withSplitAddress R W T P) i)) : GridSpan a b c r :=
  grid_of_paired_receipt_certificates R next (withSplitAddress R W T P) h

#print axioms CatalogMaskTrace.origin
#print axioms catalog_survivors_ge
#print axioms catalog_third_of_forward
#print axioms catalog_receiver_from_receipt
#print axioms catalog_grid_of_receivers
end
end RectangularH3.SmallWide.Paired186
