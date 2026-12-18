import SplitTicket159
import SplitReadback158
import SplitOrdinary161

namespace RectangularH3.SmallWide.Paired186
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split161
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}
variable {next : Equiv.Perm (Fin a)} {W T : Fin a → ℕ}
variable (R : (Σ i, Fin (M i)) ≃ Fin r) (P : ∀ i, Fin (M i) → Fin a)

/-- Actual zero-tail packet data. Both leading core and trailing plain
mixed-tangent products use this one receiver-independent language. -/
structure CoreBand (b : ℕ) (M : Fin a → ℕ) (next : Equiv.Perm (Fin a))
    (W T : Fin a → ℕ) where
  owner : Fin a
  base : ℕ
  widthPred : ℕ
  d : ℕ
  hfull : (b-M (next owner))+d=M owner
  hd : d≤widthPred
  hfit : base+(widthPred+1)≤M owner
  hband : (base=0 ∧ widthPred+1=W owner) ∨
    (base=W owner+T owner ∧ base+(widthPred+1)=M owner)

def coreEval (q : CoreBand b M next W T) (v : Fin (q.widthPred+1)) : Fin (M q.owner) :=
  segmentEmbedding q.hfit v

def coreSelected (q : CoreBand b M next W T) (v : Fin (q.widthPred+1)) (j : Fin q.d) :
    Fin (M q.owner) := coreEval q (packetPick97 q.hd v j)

private theorem chosen_core_exists (ho : ∀ i, StrictMono (fun l : Fin (M i) => (R ⟨i,l⟩).val)) (q : CoreBand b M next W T) (v : Fin (q.widthPred+1)) :
    ∃ E : Fin (b-M (next q.owner)) ⊕ Fin q.d ≃ Fin (M q.owner),
      (∀ j,outPart E j=coreSelected q v j) ∧
      (withSplitAddress R W T P).tail (lab R q.owner (coreEval q v))=none ∧
      (∀ j,coreRoleFrom R (withSplitAddress R W T P) q.owner (coreEval q v) (outPart E j)=
        .core (R ⟨q.owner,outPart E j⟩).val (axis (P q.owner (outPart E j)))) ∧
      ∀ j l n U,
        coreRoleFrom R (withSplitAddress R W T P) q.owner (coreEval q v) l=.core n U →
        n≤(R ⟨q.owner,outPart E j⟩).val → ∃ t, outPart E t=l :=
  literal_core_selection R W T P q.owner
    q.hfull q.hd q.hfit q.hband (ho q.owner) v

def coreFrame (ho : ∀ i, StrictMono (fun l : Fin (M i) => (R ⟨i,l⟩).val)) (q : CoreBand b M next W T) (v : Fin (q.widthPred+1)) :
    Fin (b-M (next q.owner)) ⊕ Fin q.d ≃ Fin (M q.owner) :=
  Classical.choose (chosen_core_exists R P ho q v)

theorem coreFrame_selected (ho : ∀ i, StrictMono (fun l : Fin (M i) => (R ⟨i,l⟩).val)) (q : CoreBand b M next W T) (v : Fin (q.widthPred+1)) (j : Fin q.d) :
    outPart (coreFrame R P ho q v) j=coreSelected q v j :=
  (Classical.choose_spec (chosen_core_exists R P ho q v)).1 j

theorem coreSelected_val (q : CoreBand b M next W T) (v : Fin (q.widthPred+1)) (j : Fin q.d) :
    (coreSelected q v j).val=q.base+(if j.val<v.val then j.val else j.val+1) := by
  change q.base+(packetPick97 q.hd v j).val=_
  rw [packetPick_exact_val]

/-- Exact origin of a specified selected pure product. The gate uses
one finite physical minor of the actual successor quotient. The third
mark is the evaluation, not the selected middle mark. -/
theorem unit_core_or_plain_origin (ho : ∀ i, StrictMono (fun l : Fin (M i) => (R ⟨i,l⟩).val)) (g : Fin a) (q : CoreBand b M next W T)
    (v : Fin (q.widthPred+1)) (j : Fin q.d)
    (y : ListOf r b) (z : ListOf r c)
    (H : Matrix (Fin b) (Fin (b-M (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab R (next q.owner))) H)
    (hg : ((labels y (lab R q.owner)*H).submatrix
      (inPart (coreFrame R P ho q v)) id).det≠0)
    (hink : P q.owner (min (coreEval q v) (coreSelected q v j))=g) :
    box (axis g) (y (lab R q.owner (coreSelected q v j)))
      (z (lab R q.owner (coreEval q v))) ∈ sameRaw R next (withSplitAddress R W T P) y z := by
  let E := coreFrame R P ho q v
  have h := Classical.choose_spec (chosen_core_exists R P ho q v)
  let l := outPart E j
  have hp := h.2.2.1 j
  have hr := literal_selected_core R next (withSplitAddress R W T P) y z q.owner (coreEval q v)
    H hH E j hg (R ⟨q.owner,l⟩).val (axis (P q.owner l)) h.2.1 hp (h.2.2.2 j)
  have ht := literal_core_token_ink R W T P q.owner
    (coreEval q v) l (ho q.owner)
  change box (if (withSplitAddress R W T P).order (R ⟨q.owner,coreEval q v⟩) <
      (R ⟨q.owner,l⟩).val then
      (withSplitAddress R W T P).ink (R ⟨q.owner,coreEval q v⟩)
      else axis (P q.owner l))
    (y (lab R q.owner l)) (z (lab R q.owner (coreEval q v))) ∈ sameRaw R next (withSplitAddress R W T P) y z at hr
  rw [ht] at hr
  have he : l=coreSelected q v j := coreFrame_selected R P ho q v j
  rwa [he,hink] at hr

structure TailBand (b : ℕ) (M : Fin a → ℕ) (next : Equiv.Perm (Fin a))
    (W T : Fin a → ℕ) where
  owner : Fin a
  d : ℕ
  hfull : (b-M (next owner))+d=M owner
  hfit : W owner+T owner≤M owner
  hd : d≤W owner

def tailEval (q : TailBand b M next W T) (v : Fin (T q.owner)) : Fin (M q.owner) :=
  tailTicketEvaluation q.hfit v

def tailSelected (q : TailBand b M next W T) (v : Fin (T q.owner)) (j : Fin v.val) :
    Fin (M q.owner) :=
  segmentEmbedding (show W q.owner+v.val≤M q.owner by have := v.isLt; have := q.hfit; omega) j

private theorem chosen_tail_exists (q : TailBand b M next W T) (v : Fin (T q.owner)) (hv : v.val≤q.d) :
    ∃ E : Fin (b-M (next q.owner)) ⊕ Fin q.d ≃ Fin (M q.owner),
      (∀ j,outPart E j=tailTicketPick q.hfit q.hd v hv j) ∧
      (∀ u : Fin v.val, ∃ j, outPart E j=tailSelected q v u) ∧
      ∀ l n V, tailRoleFrom R (withSplitAddress R W T P) q.owner (tailEval q v) l=.tail n V →
        n<v.val+1 → ∃ u : Fin v.val,tailSelected q v u=l :=
  literal_tail_ticket_selection R W T P q.owner q.hfull q.hfit q.hd v hv

def tailFrame (q : TailBand b M next W T) (v : Fin (T q.owner)) (hv : v.val≤q.d) :
    Fin (b-M (next q.owner)) ⊕ Fin q.d ≃ Fin (M q.owner) :=
  Classical.choose (chosen_tail_exists R P q v hv)

theorem unit_earlier_origin (g : Fin a) (q : TailBand b M next W T)
    (v : Fin (T q.owner)) (hv : v.val≤q.d) (j : Fin v.val)
    (y : ListOf r b) (z : ListOf r c)
    (H : Matrix (Fin b) (Fin (b-M (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab R (next q.owner))) H)
    (hg : ((labels y (lab R q.owner)*H).submatrix
      (inPart (tailFrame R P q v hv)) id).det≠0)
    (hink : P q.owner (tailSelected q v j)=g) :
    box (axis g) (y (lab R q.owner (tailSelected q v j)))
      (z (lab R q.owner (tailEval q v))) ∈ sameRaw R next (withSplitAddress R W T P) y z := by
  let E := tailFrame R P q v hv
  have h := Classical.choose_spec (chosen_tail_exists R P q v hv)
  obtain ⟨e,he⟩ := h.2.1 j
  change outPart E e=tailSelected q v j at he
  have ht : (withSplitAddress R W T P).tail (lab R q.owner (tailEval q v))=some (v.val+1) :=
    literal_tail_ticket_eval R W T P q.owner q.hfit v
  have hr : tailRoleFrom R (withSplitAddress R W T P) q.owner (tailEval q v) (tailSelected q v j)=
    .tail (j.val+1) (axis (P q.owner (tailSelected q v j))) :=
    literal_tail_ticket_role R W T P q.owner q.hfit v j
  have hr' : tailRoleFrom R (withSplitAddress R W T P) q.owner (tailEval q v) (outPart E e)=
    .tail (j.val+1) (axis g) := by
    rw [he,hr,hink]
  have hrow := literal_selected_earlier R next (withSplitAddress R W T P) y z q.owner (tailEval q v)
    H hH E e hg (v.val+1) (j.val+1) (axis g) ht (by have := j.isLt; omega) hr' (by
      intro l n U hp hn
      obtain ⟨k,hk⟩ := h.2.2 l n U hp (by have := j.isLt; omega)
      obtain ⟨f,hf⟩ := h.2.1 k
      exact ⟨f,hf.trans hk⟩)
  rwa [he] at hrow

theorem unit_ordinary_origin (g : Fin a) (m₀ : Fin r) (y : ListOf r b) (z : ListOf r c) :
    box (axis g) (y m₀) (z m₀) ∈ sameRaw R next (withSplitAddress R W T P) y z :=
  ordinary_split_row _ _ _ _ _ _ _ _ _

#print axioms unit_core_or_plain_origin
#print axioms unit_earlier_origin
end
end RectangularH3.SmallWide.Paired186
