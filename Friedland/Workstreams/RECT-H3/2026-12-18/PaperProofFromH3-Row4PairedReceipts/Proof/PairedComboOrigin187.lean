import PairedUnitGeometry186
import SplitFixedPhysical161

namespace RectangularH3.SmallWide.Paired186
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split161
open RectangularH3.SmallWide.Split160
noncomputable section

variable {a b c r : ℕ} {M W T : Fin a → ℕ}
variable {next : Equiv.Perm (Fin a)}
variable (R : (Σ i, Fin (M i)) ≃ Fin r) (P : ∀ i, Fin (M i) → Fin a)

abbrev FixedTailFrame (q : TailBand b M next W T) :=
  Fin (b-M (next q.owner)) ⊕ Fin q.d ≃ Fin (M q.owner)

/-- The *entire* original tail, including pure rows routed elsewhere,
occupies the initial free coordinates in this fixed frame. -/
def TailAligned (q : TailBand b M next W T) (E : FixedTailFrame q) : Prop :=
  ∀ j : Fin q.d, j.val<T q.owner → (outPart E j).val=W q.owner+j.val

def fixedTailEmbedding (q : TailBand b M next W T) : Fin q.d ↪ Fin (M q.owner) where
  toFun j := ⟨if j.val<T q.owner then W q.owner+j.val else j.val-T q.owner,by
    have hd := q.hd
    have hf := q.hfit
    have hj := j.isLt
    split <;> omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have hd := q.hd
    have ev := congrArg Fin.val he
    change (if i.val<T q.owner then W q.owner+i.val else i.val-T q.owner)=
      (if j.val<T q.owner then W q.owner+j.val else j.val-T q.owner) at ev
    split at ev <;> split at ev <;> omega

theorem fixed_tail_frame_exists (q : TailBand b M next W T) :
    ∃ E : FixedTailFrame q, TailAligned q E := by
  obtain ⟨E,hE⟩ := packet_pivot_equiv97 q.hfull (fixedTailEmbedding q)
  refine ⟨E,fun j hj => ?_⟩
  rw [hE]
  change (if j.val<T q.owner then W q.owner+j.val else j.val-T q.owner)=_
  rw [if_pos hj]

private theorem fixed_earlier_cover (q : TailBand b M next W T) (hq : T q.owner≤q.d)
    (E : FixedTailFrame q) (hE : TailAligned q E)
    (t : Fin (T q.owner)) (l : Fin (M q.owner)) (n : ℕ) (V : Coords a)
    (hr : tailRoleFrom R (withSplitAddress R W T P) q.owner (tailEval q t) l=.tail n V)
    (hn : n<t.val+1) :
    ∃ k : Fin q.d,k.val<t.val ∧ outPart E k=l := by
  obtain ⟨u,hu⟩ := literal_tail_ticket_earlier R W T P q.owner q.hfit t l n V hr hn
  have hu' := u.isLt
  have ht := t.isLt
  let k : Fin q.d := ⟨u.val,by omega⟩
  refine ⟨k,hu',Fin.ext ?_⟩
  exact (hE k (by change u.val<T q.owner; omega)).trans hu.symm

def fixedCoreMid (R : (Σ i, Fin (M i)) ≃ Fin r) (q : TailBand b M next W T)
    (E : FixedTailFrame q) (y : ListOf r b)
    (H : Matrix (Fin b) (Fin (b-M (next q.owner))) ℂ) (k : Fin q.d) : Coords b :=
  vecMul (coreMask (W q.owner) (donorFrame E (labels y (lab R q.owner)*H) k))
    (labels y (lab R q.owner))

/-- Genuine masked combination on exactly the supplied common marks.
The donor frame kills every earlier original tail because k is surviving.
The only geometric hypothesis is the real successor quotient split. -/
theorem fixed_tail_core_origin (q : TailBand b M next W T) (hq : T q.owner≤q.d) (g : Fin a)
    (y : ListOf r b) (z : ListOf r c)
    (H : Matrix (Fin b) (Fin (b-M (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab R (next q.owner))) H)
    (E : FixedTailFrame q) (hE : TailAligned q E)
    (t : Fin (T q.owner)) (k : Fin q.d) (hk : t.val≤k.val)
    (hink : P q.owner (tailEval q t)=g) :
    box (axis g) (fixedCoreMid R q E y H k)
      (z (lab R q.owner (tailEval q t))) ∈ sameRaw R next (withSplitAddress R W T P) y z := by
  have hi : (withSplitAddress R W T P).ink (lab R q.owner (tailEval q t))=axis g := by
    change (withSplitAddress R W T P).ink (R ⟨q.owner,tailEval q t⟩)=_
    rw [split_paint_at,hink]
  rw [← hi]
  unfold fixedCoreMid
  apply literal_fixed_core R next (withSplitAddress R W T P) y z q.owner
    (tailEval q t) H hH E k (t.val+1) (W q.owner)
    (literal_tail_ticket_eval R W T P q.owner q.hfit t)
  · intro l
    exact literal_tail_ticket_core_mask R W T P q.owner q.hfit t l
  · intro l n V hr hn
    obtain ⟨j,hj,he⟩ := fixed_earlier_cover R P q hq E hE t l n V hr hn
    refine ⟨j,he,fun h => ?_⟩
    exact (not_lt_of_ge hk) (h ▸ hj)

/-- The two receipt integers are kept literal: requested evaluation label
and surviving frame slot. The typed evaluation follows from the actual
roster start, not from a numerical coincidence in a specialization. -/
theorem fixed_tail_core_receipt_origin
    (q : TailBand b M next W T) (hq : T q.owner≤q.d) (g : Fin a)
    (start : ℕ) (hlabel : ∀ l : Fin (M q.owner), (lab R q.owner l).val=start+l.val)
    (y : ListOf r b) (z : ListOf r c)
    (H : Matrix (Fin b) (Fin (b-M (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab R (next q.owner))) H)
    (E : FixedTailFrame q) (hE : TailAligned q E)
    (eval : Fin r) (t k : ℕ) (ht : t<T q.owner) (hk : k<q.d) (htk : t≤k)
    (he : eval.val=start+W q.owner+t)
    (hink : ∀ l : Fin (M q.owner), l.val=W q.owner+t → P q.owner l=g) :
    box (axis g) (fixedCoreMid R q E y H ⟨k,hk⟩)
      (z eval) ∈ sameRaw R next (withSplitAddress R W T P) y z := by
  let u : Fin (T q.owner) := ⟨t,ht⟩
  have hv : (tailEval q u).val=W q.owner+t := rfl
  have hl : lab R q.owner (tailEval q u)=eval := by
    apply Fin.ext
    rw [hlabel,hv,he]; omega
  rw [←hl]
  exact fixed_tail_core_origin R P q hq g y z H hH E hE u ⟨k,hk⟩ htk (hink _ hv)

#print axioms fixed_tail_frame_exists
#print axioms fixed_tail_core_origin
#print axioms fixed_tail_core_receipt_origin
end
end RectangularH3.SmallWide.Paired186
