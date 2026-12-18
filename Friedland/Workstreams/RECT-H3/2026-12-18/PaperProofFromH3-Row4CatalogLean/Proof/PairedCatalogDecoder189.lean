import PairedTaggedClose188
import PairedBankRaw187
import SplitUnitRankTemplate168

/-! Draft common decoder for a pure-or-single-bank middle receipt.
Every matrix, projected column, and raw tag uses the same seat decoder
and bank column permutation. No parameter has the pilot's literal size. -/
namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ} {g : Fin a}

/-- The order is the exact bank-column to ordered receipt bijection.
The same donor frame appears in the polynomial matrix and its rows. -/
structure CatalogBank (R : (Σ i, Fin (M i)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (F : MidFrames b M) (g : Fin a) where
  donor : Fin a
  spec : BankSpec
  ok : BankOK r b (M donor) (M (next donor)) (M g)
    (M donor-(b-M (next donor))) spec
  frame : Fin (b-M (next donor)) ⊕ Fin (M donor-(b-M (next donor))) ≃ Fin (M donor)
  order : BankIndex spec ≃ Fin (b-M g)
  receiver : (frozenLabels ok).receiver = lab R g
  disjoint : ∀ i j, outPart (F (next donor)) i ≠ outPart (F g) j

variable {R : (Σ i,Fin (M i)) ≃ Fin r} {next : Equiv.Perm (Fin a)}
  {F : MidFrames b M}

def CatalogBank.matrix (B : CatalogBank R next F g) :
    Matrix (Fin (b-M g)) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ) :=
  bankMatrix B.ok (F (next B.donor)) (F g) B.frame B.order

def CatalogBank.row (B : CatalogBank R next F g)
    (x : RawVar r b → ℂ) (j : Fin (b-M g)) : Coords b :=
  fun k => eval x (nestedRow (frozenLabels B.ok) (F (next B.donor)) B.frame
    (unitsEmb B.ok) (survivorsEmb B.ok) B.spec.cutoff (B.order.symm j) k)

def CatalogBank.tag (B : CatalogBank R next F g) (j : Fin (b-M g)) : Option (Fin r) :=
  bankRawLabel B.ok (B.order.symm j)

theorem CatalogBank.localRank (B : CatalogBank R next F g) :
    ∃ x : RawVar r b → ℂ, Function.Surjective ((B.matrix.map (eval x)).mulVec) := by
  obtain ⟨x,hx⟩ := bank_matrix_local B.ok (F (next B.donor)) (F g)
    B.frame B.order B.disjoint
  refine ⟨x,?_⟩
  change Function.Surjective (((bankMatrix B.ok (F (next B.donor)) (F g)
    B.frame B.order).map (eval x)).mulVec)
  rw [hx]
  exact fun v => ⟨v, Matrix.one_mulVec v⟩

theorem CatalogBank.projectCol (B : CatalogBank R next F g)
    (x : RawVar r b → ℂ) (j : Fin (b-M g)) :
    vecMul (B.row x j) (middleChart R F x g) = (B.matrix.map (eval x)).col j := by
  have h := bank_column_readback B.ok (F (next B.donor)) (F g) B.frame B.order x j
  dsimp only at h
  rw [B.receiver] at h
  have hm : (markRows (b:=b) (lab R g)).map (eval x) =
      labels (middleRaw x) (lab R g) := by
    funext i k
    change eval x (rawPoly (lab R g i) k) = x (lab R g i,k)
    simp only [rawPoly,eval_X]
  rw [middleChart,middlePoly,eval_polyHead,hm]
  exact h

theorem CatalogBank.readRaw (B : CatalogBank R next F g)
    (x : RawVar r b → ℂ) (j : Fin (b-M g)) (l : Fin r)
    (h : B.tag j = some l) : B.row x j = middleRaw x l :=
  bank_raw_label_eval B.ok (F (next B.donor)) B.frame x (B.order.symm j) h

variable {I J S : Type*}

/-- One shared decoder, so no per-receiver inverse-slot proof is needed
for the structural tag/readback theorem. External receipt checks are
equalities to the resulting tags in stored order. -/
structure CatalogMiddle (R : (Σ i,Fin (M i)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (F : MidFrames b M) (g : Fin a)
    (I J S : Type*) where
  unit : UnitBlock (I:=I) (b:=b) (lab R g)
  bank : J → CatalogBank R next F g
  decode : S → I ⊕ J

variable (B : CatalogMiddle R next F g I J S)

def CatalogMiddle.matrix (s : S) :
    Matrix (Fin (b-M g)) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ) :=
  Sum.elim (unitPoly B.unit (F g)) (fun i => (B.bank i).matrix) (B.decode s)

def CatalogMiddle.row (x : RawVar r b → ℂ) (s : S) (j : Fin (b-M g)) : Coords b :=
  Sum.elim (fun i => middleRaw x (B.unit.labels i j))
    (fun i => (B.bank i).row x j) (B.decode s)

def CatalogMiddle.tag (s : S) (j : Fin (b-M g)) : Option (Fin r) :=
  Sum.elim (fun i => some (B.unit.labels i j)) (fun i => (B.bank i).tag j) (B.decode s)

theorem CatalogMiddle.localRank (s : S) :
    ∃ x : RawVar r b → ℂ, Function.Surjective (((B.matrix s).map (eval x)).mulVec) := by
  cases h : B.decode s with
  | inl i => simpa only [CatalogMiddle.matrix,h,Sum.elim_inl] using unitPoly_local B.unit (F g) i
  | inr i => simpa only [CatalogMiddle.matrix,h,Sum.elim_inr] using (B.bank i).localRank

theorem CatalogMiddle.projectCol (x : RawVar r b → ℂ) (s : S) (j : Fin (b-M g)) :
    vecMul (B.row x s j) (middleChart R F x g) = ((B.matrix s).map (eval x)).col j := by
  cases h : B.decode s with
  | inl i =>
    simp only [CatalogMiddle.row,CatalogMiddle.matrix,h,Sum.elim_inl,middleChart,middlePoly]
    exact (unitPoly_col B.unit (F g) i x j).symm
  | inr i =>
    simpa only [CatalogMiddle.row,CatalogMiddle.matrix,h,Sum.elim_inr] using (B.bank i).projectCol x j

theorem CatalogMiddle.readRaw (x : RawVar r b → ℂ) (s : S) (j : Fin (b-M g)) (l : Fin r)
    (htag : B.tag s j = some l) : B.row x s j = middleRaw x l := by
  cases h : B.decode s with
  | inl i =>
    have hl : (B.unit.labels i j) = l := by
      apply Option.some.inj
      simpa only [CatalogMiddle.tag,h,Sum.elim_inl] using htag
    simp only [CatalogMiddle.row,h,Sum.elim_inl,hl]
  | inr i =>
    have ht : (B.bank i).tag j = some l := by
      simpa only [CatalogMiddle.tag,h,Sum.elim_inr] using htag
    simpa only [CatalogMiddle.row,h,Sum.elim_inr] using (B.bank i).readRaw x j l ht

/-- A genuine masked row is the sole nonraw case. This extracts its exact
bank and survivor index without repeating an arbitrary-point proof. -/
theorem CatalogMiddle.masked (s : S) (j : Fin (b-M g)) (h : B.tag s j = none) :
    ∃ i : J, ∃ k : Fin (B.bank i).spec.survivors.length,
      B.decode s = .inr i ∧ (B.bank i).order.symm j = .inl (.inr k) := by
  cases hs : B.decode s with
  | inl i => simp [CatalogMiddle.tag,hs] at h
  | inr i =>
    have ht : bankRawLabel (B.bank i).ok ((B.bank i).order.symm j) = none := by
      simpa only [CatalogMiddle.tag,hs,Sum.elim_inr,CatalogBank.tag] using h
    generalize hj : (B.bank i).order.symm j = q at ht
    rcases q with (q|q)|(q|q)
    · simp [bankRawLabel] at ht
    · exact ⟨i,q,rfl,hj⟩
    · simp [bankRawLabel] at ht
    · simp [bankRawLabel] at ht

/-- One bridge for all receivers: third receipt checks and finite tag
agreement can be supplied separately from the genuine masked origin. -/
theorem catalog_certificate
    (B : CatalogMiddle R next F g I J (Fin (c-thirdDim M next g)))
    (nf : ∀ i, next i ≠ i) (D : SplitAddress a r)
    (T : Fin (thirdDim M next g) ⊕ Fin (c-thirdDim M next g) ≃ Fin c)
    (label : Fin (c-thirdDim M next g) → Fin (b-M g) → Fin r)
    (slot : Fin r → Fin (c-thirdDim M next g))
    (size : ∀ i, b-M (next i) ≤ M i)
    (outside : ∀ s j, (R.symm (label s j)).1 ≠ g ∧
      (R.symm (label s j)).1 ≠ next.symm g)
    (fits : ∀ s j, slot (label s j) = s)
    (rawTag : Fin (c-thirdDim M next g) → Fin (b-M g) → Option (Fin r))
    (tagAgree : ∀ s j, rawTag s j = B.tag s j)
    (rawOrigin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c), ChartsAt R next F x →
      ∀ s j l, rawTag s j = some l → box (axis g) (middleRaw x l) (z (label s j)) ∈
        sameRaw R next D (middleRaw x) z)
    (maskedOrigin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c), ChartsAt R next F x →
      ∀ s j i, B.decode s = .inr i →
        ∀ k : Fin (B.bank i).spec.survivors.length, (B.bank i).order.symm j = .inl (.inr k) →
          box (axis g) ((B.bank i).row x j) (z (label s j)) ∈
            sameRaw R next D (middleRaw x) z) :
    Nonempty (PairedReceiptCertificate (b:=b) (c:=c) R next D g) := by
  refine paired_certificate_of_tagged_middle R next nf D F T label slot size outside fits
    B.matrix B.row B.localRank (fun x _ => B.projectCol x) rawTag ?_ rawOrigin ?_
  · intro x s j l h
    exact B.readRaw x s j l ((tagAgree s j).symm.trans h)
  · intro x z hx s j h
    obtain ⟨i,k,hi,hk⟩ := B.masked s j ((tagAgree s j).symm.trans h)
    simpa only [CatalogMiddle.row,hi,Sum.elim_inr] using maskedOrigin x z hx s j i hi k hk

#print axioms CatalogMiddle.localRank
#print axioms CatalogMiddle.projectCol
#print axioms CatalogMiddle.readRaw
#print axioms CatalogMiddle.masked
#print axioms catalog_certificate

end
end RectangularH3.SmallWide.Paired186
