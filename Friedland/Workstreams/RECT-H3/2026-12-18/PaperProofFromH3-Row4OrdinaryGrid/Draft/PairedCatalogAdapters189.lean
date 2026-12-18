import PairedComboReadback187
import PairedUnitRecognition186
import SplitFrozenNestedVandermonde172

/-! Draft extraction of two shape-independent adapters from the verified
(16,71,131) path. The receipt checks, and kernel replay of this file,
remain obligations; no catalog-wide theorem is asserted. -/
namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

variable {a b c r : ℕ} {M W T : Fin a → ℕ}
variable {next : Equiv.Perm (Fin a)}

abbrev catalogDefaultFrame (fits : ∀ g, M g ≤ b) (g : Fin a) :
    Fin (M g) ⊕ Fin (b-M g) ≃ Fin b :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (fits g)))

def catalogOtherFrame (fits : ∀ g, M g ≤ b) (overlap : ∀ g i, b-M i ≤ M g)
    (g i : Fin a) : Fin (M i) ⊕ Fin (b-M i) ≃ Fin b :=
  Classical.choose (choose_fixed_successor_frame (b:=b) (s:=M i) (catalogDefaultFrame fits g)
    (Nat.add_sub_of_le (fits i)) (overlap g i))

theorem catalogOtherFrame_disjoint (fits : ∀ g, M g ≤ b) (overlap : ∀ g i, b-M i ≤ M g)
    (g i : Fin a) :
    ∀ j k, outPart (catalogOtherFrame fits overlap g i) j ≠ outPart (catalogDefaultFrame fits g) k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=b) (s:=M i) (catalogDefaultFrame fits g)
    (Nat.add_sub_of_le (fits i)) (overlap g i))

/-- One middle chart per owner, shared by all slots of the receiver. -/
def catalogFrames (fits : ∀ g, M g ≤ b) (overlap : ∀ g i, b-M i ≤ M g)
    (g : Fin a) : MidFrames b M := fun i =>
  if h : i = g then
    (Equiv.cast (congrArg (fun i => Fin (M i) ⊕ Fin (b-M i)) h)).trans (catalogDefaultFrame fits g)
  else catalogOtherFrame fits overlap g i

theorem catalogFrames_self (fits : ∀ g, M g ≤ b) (overlap : ∀ g i, b-M i ≤ M g)
    (g : Fin a) : catalogFrames fits overlap g g = catalogDefaultFrame fits g := by
  simp [catalogFrames]

theorem catalogFrames_disjoint (fits : ∀ g, M g ≤ b) (overlap : ∀ g i, b-M i ≤ M g)
    (g i : Fin a) (hne : i ≠ g) :
    ∀ j k, outPart (catalogFrames fits overlap g i) j ≠ outPart (catalogFrames fits overlap g g) k := by
  rw [catalogFrames_self]
  simpa only [catalogFrames,dif_neg hne] using catalogOtherFrame_disjoint fits overlap g i

/-- Do not assume the stock sum-frame aligns the original tail:
its first free index is b-M(successor), not necessarily W(owner).
Use the same aligned frame both in the bank matrix and physical row. -/
def catalogTailFrame (q : TailBand b M next W T) : FixedTailFrame q :=
  Classical.choose (fixed_tail_frame_exists q)

theorem catalogTailFrame_aligned (q : TailBand b M next W T) :
    TailAligned q (catalogTailFrame q) :=
  Classical.choose_spec (fixed_tail_frame_exists q)

/-- Choose the dependent band dimension definitionally equal to BankOK's
free dimension. The same frame can then be used for the polynomial bank
and the physical row without an additional transport over `Fin`. -/
def catalogBankBand (owner : Fin a)
    (room : b-M (next owner) ≤ M owner)
    (fit : W owner+T owner ≤ M owner)
    (cap : M owner-(b-M (next owner)) ≤ W owner) : TailBand b M next W T where
  owner := owner
  d := M owner-(b-M (next owner))
  hfull := Nat.add_sub_of_le room
  hfit := fit
  hd := cap

def catalogBankTailFrame (owner : Fin a)
    (room : b-M (next owner) ≤ M owner)
    (fit : W owner+T owner ≤ M owner)
    (cap : M owner-(b-M (next owner)) ≤ W owner) :
    Fin (b-M (next owner)) ⊕ Fin (M owner-(b-M (next owner))) ≃ Fin (M owner) :=
  catalogTailFrame (catalogBankBand owner room fit cap)

theorem catalogBankTailFrame_aligned (owner : Fin a)
    (room : b-M (next owner) ≤ M owner)
    (fit : W owner+T owner ≤ M owner)
    (cap : M owner-(b-M (next owner)) ≤ W owner) :
    TailAligned (catalogBankBand owner room fit cap) (catalogBankTailFrame owner room fit cap) :=
  catalogTailFrame_aligned (catalogBankBand owner room fit cap)

/-- Generic masked-survivor origin for an exact ordered bank receipt.
Only the integer labels and the common chart are supplied by callers. -/
theorem catalog_combo_origin
    {u v o i nm : ℕ} (R : (Σ i, Fin (M i)) ≃ Fin r) (P : ∀ i, Fin (M i) → Fin a)
    (start : Fin a → ℕ) (labelVal : ∀ g (j : Fin (M g)), (lab R g j).val = start g + j.val)
    (F : MidFrames b M) (g : Fin a) (q : TailBand b M next W T)
    (hq : T q.owner ≤ q.d)
    (B : Labels r (M q.owner) (M (next q.owner)) nm o i)
    (hd : B.donor = lab R q.owner) (hs : B.successor = lab R (next q.owner))
    (S : Fin (M (next q.owner)) ⊕ Fin (b-M (next q.owner)) ≃ Fin b)
    (hS : S = F (next q.owner))
    (E : FixedTailFrame q) (hE : TailAligned q E)
    (U : Fin u ↪ Fin (M q.owner)) (V : Fin v ↪ Fin q.d)
    (x : RawVar r b → ℂ) (z : ListOf r c) (hx : ChartsAt R next F x)
    (ev : Fin r) (j : Fin v) (t : Fin (T q.owner))
    (hslot : t.val ≤ (V j).val) (hev : ev.val = start q.owner + W q.owner + t.val)
    (hpaint : P q.owner (tailEval q t) = g) :
    box (axis g)
      (fun k => eval x (nestedRow B S E U V (W q.owner) (.inl (.inr j)) k)) (z ev) ∈
        sameRaw R next (withSplitAddress R W T P) (middleRaw x) z := by
  let H := middleChart R F x (next q.owner)
  have hh : H = literalHeadQuotient S (labels (middleRaw x) (lab R (next q.owner))) := by
    change middleChart R F x (next q.owner) = _
    have hl : (markRows (b:=b) (lab R (next q.owner))).map (eval x) =
        labels (middleRaw x) (lab R (next q.owner)) :=
      evalMarkRows (lab R (next q.owner)) (middleRaw x)
    rw [middleChart,middlePoly,eval_polyHead,hl,hS]
  rw [fixed_core_nested_eval R q B hd hs S E U V x H hh j]
  change box (axis g) (fixedCoreMid R q E (middleRaw x) H (V j)) (z ev) ∈
    sameRaw R next (withSplitAddress R W T P) (middleRaw x) z
  refine fixed_tail_core_receipt_origin R P q hq g (start q.owner) (labelVal q.owner)
    (middleRaw x) z H (hx.1 (next q.owner)) E hE ev t.val (V j).val t.isLt
    (V j).isLt hslot hev ?_
  intro l hl
  have he : l = tailEval q t := Fin.ext hl
  rwa [he]

#print axioms catalogFrames_disjoint
#print axioms catalogTailFrame_aligned
#print axioms catalog_combo_origin
end
end RectangularH3.SmallWide.Paired186

namespace RectangularH3.SmallWide.Paired186
open RectangularH3.Packet RectangularH3.SmallWide.Split158
noncomputable section
variable {a b r : ℕ} {M W T : Fin a → ℕ}
variable {next : Equiv.Perm (Fin a)}

/-- Both a leading-core pure product and a trailing-band pure product
are decoded by the existing CoreBand theorem. The caller supplies the
finite source-band selection rather than guessing it from a width. -/
theorem catalog_banded_unit
    (R : (Σ i, Fin (M i)) ≃ Fin r) (P : ∀ i, Fin (M i) → Fin a)
    (start : Fin a → ℕ) (labelVal : ∀ g (j : Fin (M g)), (lab R g j).val = start g+j.val)
    (g : Fin a) (middle ev : Fin r) (q : CoreBand b M next W T)
    (hm : start q.owner+q.base ≤ middle.val ∧ middle.val < start q.owner+q.base+(q.widthPred+1))
    (he : start q.owner+q.base ≤ ev.val ∧ ev.val < start q.owner+q.base+(q.widthPred+1))
    (hne : middle.val ≠ ev.val)
    (hsel : (if middle.val < ev.val then middle.val-(start q.owner+q.base)
      else middle.val-(start q.owner+q.base)-1) < q.d)
    (hpaint : ∀ l : Fin (M q.owner), l.val = min middle.val ev.val-start q.owner → P q.owner l = g) :
    UnitOrigin (b:=b) (next:=next) (W:=W) (T:=T) R P g middle ev :=
  unit_recognize_core R P start labelVal g q middle ev hm he hne hsel hpaint

#print axioms catalog_banded_unit
end
end RectangularH3.SmallWide.Paired186
