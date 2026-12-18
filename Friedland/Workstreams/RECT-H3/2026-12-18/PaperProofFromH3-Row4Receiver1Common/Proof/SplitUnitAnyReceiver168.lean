import SplitTicket159
import SplitReadback158
import SplitPilotThird159
import SplitOrdinary161
import SplitProjectedGate160

namespace RectangularH3.SmallWide.Split168
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split161
noncomputable section

/-- Actual zero-tail packet data. Both leading core and trailing plain
mixed-tangent products use this one receiver-independent language. -/
structure CoreBand where
  owner : Fin 15
  base : ℕ
  widthPred : ℕ
  d : ℕ
  hfull : (66-m (next owner))+d=m owner
  hd : d≤widthPred
  hfit : base+(widthPred+1)≤m owner
  hband : (base=0 ∧ widthPred+1=core owner) ∨
    (base=core owner+tails owner ∧ base+(widthPred+1)=m owner)

theorem physical_order (i : Fin 15) :
    StrictMono (fun l : Fin (m i) => (roster ⟨i,l⟩).val) := by
  intro x y h
  change (roster ⟨i,x⟩).val<(roster ⟨i,y⟩).val
  rw [roster_number,roster_number]
  exact Nat.add_lt_add_left h _

def coreEval (q : CoreBand) (v : Fin (q.widthPred+1)) : Fin (m q.owner) :=
  segmentEmbedding q.hfit v

def coreSelected (q : CoreBand) (v : Fin (q.widthPred+1)) (j : Fin q.d) :
    Fin (m q.owner) := coreEval q (packetPick97 q.hd v j)

private theorem chosen_core_exists (q : CoreBand) (v : Fin (q.widthPred+1)) :
    ∃ E : Fin (66-m (next q.owner)) ⊕ Fin q.d ≃ Fin (m q.owner),
      (∀ j,outPart E j=coreSelected q v j) ∧
      address.tail (lab roster q.owner (coreEval q v))=none ∧
      (∀ j,coreRoleFrom roster address q.owner (coreEval q v) (outPart E j)=
        .core (roster ⟨q.owner,outPart E j⟩).val (axis (paint q.owner (outPart E j)))) ∧
      ∀ j l n U,
        coreRoleFrom roster address q.owner (coreEval q v) l=.core n U →
        n≤(roster ⟨q.owner,outPart E j⟩).val → ∃ t, outPart E t=l :=
  literal_core_selection roster core tails paint q.owner
    q.hfull q.hd q.hfit q.hband (physical_order q.owner) v

def coreFrame (q : CoreBand) (v : Fin (q.widthPred+1)) :
    Fin (66-m (next q.owner)) ⊕ Fin q.d ≃ Fin (m q.owner) :=
  Classical.choose (chosen_core_exists q v)

theorem coreFrame_selected (q : CoreBand) (v : Fin (q.widthPred+1)) (j : Fin q.d) :
    outPart (coreFrame q v) j=coreSelected q v j :=
  (Classical.choose_spec (chosen_core_exists q v)).1 j

theorem coreSelected_val (q : CoreBand) (v : Fin (q.widthPred+1)) (j : Fin q.d) :
    (coreSelected q v j).val=q.base+(if j.val<v.val then j.val else j.val+1) := by
  change q.base+(packetPick97 q.hd v j).val=_
  rw [packetPick_exact_val]

/-- Exact origin of a specified selected pure product. The gate uses
one finite physical minor of the actual successor quotient. The third
mark is the evaluation, not the selected middle mark. -/
theorem unit_core_or_plain_origin (g : Fin 15) (q : CoreBand)
    (v : Fin (q.widthPred+1)) (j : Fin q.d)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin (66-m (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next q.owner))) H)
    (hg : ((labels y (lab roster q.owner)*H).submatrix
      (inPart (coreFrame q v)) id).det≠0)
    (hink : paint q.owner (min (coreEval q v) (coreSelected q v j))=g) :
    box (axis g) (y (lab roster q.owner (coreSelected q v j)))
      (z (lab roster q.owner (coreEval q v))) ∈ sameRaw roster next address y z := by
  let E := coreFrame q v
  have h := Classical.choose_spec (chosen_core_exists q v)
  let l := outPart E j
  have hp := h.2.2.1 j
  have hr := literal_selected_core roster next address y z q.owner (coreEval q v)
    H hH E j hg (roster ⟨q.owner,l⟩).val (axis (paint q.owner l)) h.2.1 hp (h.2.2.2 j)
  have ht := literal_core_token_ink roster core tails paint q.owner
    (coreEval q v) l (physical_order q.owner)
  change box (if (withSplitAddress roster core tails paint).order (roster ⟨q.owner,coreEval q v⟩) <
      (roster ⟨q.owner,l⟩).val then
      (withSplitAddress roster core tails paint).ink (roster ⟨q.owner,coreEval q v⟩)
      else axis (paint q.owner l))
    (y (lab roster q.owner l)) (z (lab roster q.owner (coreEval q v))) ∈ sameRaw roster next address y z at hr
  rw [ht] at hr
  have he : l=coreSelected q v j := coreFrame_selected q v j
  rwa [he,hink] at hr

structure TailBand where
  owner : Fin 15
  d : ℕ
  hfull : (66-m (next owner))+d=m owner
  hfit : core owner+tails owner≤m owner
  hd : d≤core owner

def tailEval (q : TailBand) (v : Fin (tails q.owner)) : Fin (m q.owner) :=
  tailTicketEvaluation q.hfit v

def tailSelected (q : TailBand) (v : Fin (tails q.owner)) (j : Fin v.val) :
    Fin (m q.owner) :=
  segmentEmbedding (show core q.owner+v.val≤m q.owner by have := v.isLt; have := q.hfit; omega) j

private theorem chosen_tail_exists (q : TailBand) (v : Fin (tails q.owner)) (hv : v.val≤q.d) :
    ∃ E : Fin (66-m (next q.owner)) ⊕ Fin q.d ≃ Fin (m q.owner),
      (∀ j,outPart E j=tailTicketPick q.hfit q.hd v hv j) ∧
      (∀ u : Fin v.val, ∃ j, outPart E j=tailSelected q v u) ∧
      ∀ l n V, tailRoleFrom roster address q.owner (tailEval q v) l=.tail n V →
        n<v.val+1 → ∃ u : Fin v.val,tailSelected q v u=l :=
  literal_tail_ticket_selection roster core tails paint q.owner q.hfull q.hfit q.hd v hv

def tailFrame (q : TailBand) (v : Fin (tails q.owner)) (hv : v.val≤q.d) :
    Fin (66-m (next q.owner)) ⊕ Fin q.d ≃ Fin (m q.owner) :=
  Classical.choose (chosen_tail_exists q v hv)

theorem unit_earlier_origin (g : Fin 15) (q : TailBand)
    (v : Fin (tails q.owner)) (hv : v.val≤q.d) (j : Fin v.val)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin (66-m (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next q.owner))) H)
    (hg : ((labels y (lab roster q.owner)*H).submatrix
      (inPart (tailFrame q v hv)) id).det≠0)
    (hink : paint q.owner (tailSelected q v j)=g) :
    box (axis g) (y (lab roster q.owner (tailSelected q v j)))
      (z (lab roster q.owner (tailEval q v))) ∈ sameRaw roster next address y z := by
  let E := tailFrame q v hv
  have h := Classical.choose_spec (chosen_tail_exists q v hv)
  obtain ⟨e,he⟩ := h.2.1 j
  change outPart E e=tailSelected q v j at he
  have ht : address.tail (lab roster q.owner (tailEval q v))=some (v.val+1) :=
    literal_tail_ticket_eval roster core tails paint q.owner q.hfit v
  have hr : tailRoleFrom roster address q.owner (tailEval q v) (tailSelected q v j)=
    .tail (j.val+1) (axis (paint q.owner (tailSelected q v j))) :=
    literal_tail_ticket_role roster core tails paint q.owner q.hfit v j
  have hr' : tailRoleFrom roster address q.owner (tailEval q v) (outPart E e)=
    .tail (j.val+1) (axis g) := by
    rw [he,hr,hink]
  have hrow := literal_selected_earlier roster next address y z q.owner (tailEval q v)
    H hH E e hg (v.val+1) (j.val+1) (axis g) ht (by have := j.isLt; omega) hr' (by
      intro l n U hp hn
      obtain ⟨k,hk⟩ := h.2.2 l n U hp (by have := j.isLt; omega)
      obtain ⟨f,hf⟩ := h.2.1 k
      exact ⟨f,hf.trans hk⟩)
  rwa [he] at hrow

theorem unit_ordinary_origin (g : Fin 15) (m₀ : Fin 593) (y : ListOf 593 66) (z : ListOf 593 118) :
    box (axis g) (y m₀) (z m₀) ∈ sameRaw roster next address y z :=
  ordinary_split_row _ _ _ _ _ _ _ _ _

/-- Helper for the common polynomial gate product. This works for
either core/ordinary-plain or tail-selected donor frames. -/
theorem physical_complement_gate (i : Fin 15) {d : ℕ}
    (D : Fin (m (next i)) ⊕ Fin (66-m (next i)) ≃ Fin 66)
    (E : Fin (66-m (next i)) ⊕ Fin d ≃ Fin (m i)) :
    (markRows (b:=66) ((inPart E).trans (lab roster i)) *
      polyHead (b:=66) D (markRows (lab roster (next i)))).det ≠ 0 := by
  apply projected_gate_nonzero (b:=66)
  intro u v he
  apply noFixed i
  exact congrArg Sigma.fst (roster.injective he)

#print axioms unit_core_or_plain_origin
#print axioms unit_earlier_origin
end
end RectangularH3.SmallWide.Split168
