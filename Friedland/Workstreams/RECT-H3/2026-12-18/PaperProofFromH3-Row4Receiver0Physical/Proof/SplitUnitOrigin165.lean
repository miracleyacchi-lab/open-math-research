import SplitTicket159
import SplitReadback158
import SplitPilotThird159
import SplitOrdinary161
import SplitProjectedGate160

namespace RectangularH3.SmallWide.Split165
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
theorem unit_core_or_plain_origin (q : CoreBand)
    (v : Fin (q.widthPred+1)) (j : Fin q.d)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin (66-m (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next q.owner))) H)
    (hg : ((labels y (lab roster q.owner)*H).submatrix
      (inPart (coreFrame q v)) id).det≠0)
    (hink : paint q.owner (min (coreEval q v) (coreSelected q v j))=0) :
    box (axis 0) (y (lab roster q.owner (coreSelected q v j)))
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

theorem unit_earlier_origin (q : TailBand)
    (v : Fin (tails q.owner)) (hv : v.val≤q.d) (j : Fin v.val)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin (66-m (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next q.owner))) H)
    (hg : ((labels y (lab roster q.owner)*H).submatrix
      (inPart (tailFrame q v hv)) id).det≠0)
    (hink : paint q.owner (tailSelected q v j)=0) :
    box (axis 0) (y (lab roster q.owner (tailSelected q v j)))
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
    .tail (j.val+1) (axis 0) := by
    rw [he,hr,hink]
  have hrow := literal_selected_earlier roster next address y z q.owner (tailEval q v)
    H hH E e hg (v.val+1) (j.val+1) (axis 0) ht (by have := j.isLt; omega) hr' (by
      intro l n U hp hn
      obtain ⟨k,hk⟩ := h.2.2 l n U hp (by have := j.isLt; omega)
      obtain ⟨f,hf⟩ := h.2.1 k
      exact ⟨f,hf.trans hk⟩)
  rwa [he] at hrow

theorem unit_ordinary_origin (m₀ : Fin 593) (y : ListOf 593 66) (z : ListOf 593 118) :
    box (axis 0) (y m₀) (z m₀) ∈ sameRaw roster next address y z :=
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

def lead12 : CoreBand :=
  ⟨12,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def lead13 : CoreBand :=
  ⟨13,0,14,14,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def plain13 : CoreBand :=
  ⟨13,25,14,14,by decide,by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
def earlier12 : TailBand := ⟨12,13,by decide,by decide,by decide⟩
def earlier13 : TailBand := ⟨13,14,by decide,by decide,by decide⟩


/-- The three concrete ordinary blocks have precisely d+1 marks.
Thus any distinct middle mark and evaluation in the actual block is a
selected mark, with no extra per-row rank test. -/
theorem unit_core_block_origin (q : CoreBand) (hd : q.d=q.widthPred)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin (66-m (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next q.owner))) H)
    (hg : ∀ v : Fin (q.widthPred+1), ((labels y (lab roster q.owner)*H).submatrix
      (inPart (coreFrame q v)) id).det≠0)
    (mid eval₀ : Fin (m q.owner))
    (hm : q.base≤mid.val ∧ mid.val<q.base+(q.widthPred+1))
    (he : q.base≤eval₀.val ∧ eval₀.val<q.base+(q.widthPred+1))
    (hne : mid≠eval₀) (hink : paint q.owner (min eval₀ mid)=0) :
    box (axis 0) (y (lab roster q.owner mid)) (z (lab roster q.owner eval₀)) ∈
      sameRaw roster next address y z := by
  obtain ⟨u,hu⟩ := (segmentEmbedding_range q.hfit mid).mpr hm
  obtain ⟨v,hv⟩ := (segmentEmbedding_range q.hfit eval₀).mpr he
  have hnuv : u≠v := fun h => hne (hu.symm.trans (h ▸ hv))
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hnuv
  let k : Fin q.d := ⟨j.val,by rw [hd]; exact j.isLt⟩
  have hk : (Fin.castLEEmb q.hd) k=j := Fin.ext rfl
  have hm' : coreSelected q v k=mid := by
    change segmentEmbedding q.hfit (v.succAbove ((Fin.castLEEmb q.hd) k))=mid
    rw [hk,hj]
    exact hu
  have h := unit_core_or_plain_origin q v k y z H hH (hg v) (by
    rw [hm']
    change paint q.owner (min (segmentEmbedding q.hfit v) mid)=0
    rwa [hv])
  rw [hm'] at h
  exact hv ▸ h

def allTailPick (q : TailBand) : Fin q.d ↪ Fin (m q.owner) where
  toFun j := ⟨if j.val<tails q.owner then core q.owner+j.val else j.val-tails q.owner,by
    have := j.isLt
    have := q.hfit
    have := q.hd
    split <;> omega⟩
  inj' := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have hc := q.hd
    have he := congrArg Fin.val h
    change (if i.val<tails q.owner then core q.owner+i.val else i.val-tails q.owner)=
      (if j.val<tails q.owner then core q.owner+j.val else j.val-tails q.owner) at he
    apply Fin.ext
    split at he <;> split at he <;> omega

private theorem allTail_exists (q : TailBand) :
    ∃ E : Fin (66-m (next q.owner)) ⊕ Fin q.d ≃ Fin (m q.owner),
      ∀ j,outPart E j=allTailPick q j :=
  packet_pivot_equiv97 q.hfull (allTailPick q)

def allTailFrame (q : TailBand) :
    Fin (66-m (next q.owner)) ⊕ Fin q.d ≃ Fin (m q.owner) :=
  Classical.choose (allTail_exists q)

theorem allTailFrame_covers (q : TailBand) (hq : tails q.owner≤q.d)
    (l : Fin (m q.owner))
    (hl : core q.owner≤l.val ∧ l.val<core q.owner+tails q.owner) :
    ∃ j : Fin q.d, outPart (allTailFrame q) j=l := by
  let k : Fin q.d := ⟨l.val-core q.owner,by omega⟩
  refine ⟨k,?_⟩
  have he : outPart (allTailFrame q) k=allTailPick q k :=
    Classical.choose_spec (allTail_exists q) k
  rw [he]
  apply Fin.ext
  change (if l.val-core q.owner<tails q.owner then
    core q.owner+(l.val-core q.owner) else l.val-core q.owner-tails q.owner)=l.val
  rw [if_pos (by omega)]
  omega

/-- Earlier pure products from any two actual tail marks, with a single
fixed all-tail complementary frame per owner, not one per evaluation. -/
theorem unit_tail_block_origin (q : TailBand) (hq : tails q.owner≤q.d)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin (66-m (next q.owner))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next q.owner))) H)
    (hg : ((labels y (lab roster q.owner)*H).submatrix (inPart (allTailFrame q)) id).det≠0)
    (mid eval₀ : Fin (m q.owner))
    (hm : core q.owner≤mid.val ∧ mid.val<core q.owner+tails q.owner)
    (he : core q.owner≤eval₀.val ∧ eval₀.val<core q.owner+tails q.owner)
    (hprev : mid.val<eval₀.val) (hink : paint q.owner mid=0) :
    box (axis 0) (y (lab roster q.owner mid)) (z (lab roster q.owner eval₀)) ∈
      sameRaw roster next address y z := by
  let E := allTailFrame q
  obtain ⟨k,hk⟩ := allTailFrame_covers q hq mid hm
  change outPart E k=mid at hk
  have hEval : address.tail (lab roster q.owner eval₀)=some (eval₀.val-core q.owner+1) := by
    change (withSplitAddress roster core tails paint).tail (roster ⟨q.owner,eval₀⟩)=_
    rw [split_tail_at,if_pos he]
  have hRole : tailRoleFrom roster address q.owner eval₀ (outPart E k)=
    .tail (mid.val-core q.owner+1) (axis 0) := by
    rw [hk]
    change (withSplitAddress roster core tails paint).atTail (roster ⟨q.owner,eval₀⟩)
      (roster ⟨q.owner,mid⟩)=_
    rw [split_earlier_tail_role_read roster core tails paint q.owner eval₀ mid
      (fun h => by have := congrArg Fin.val h; omega) he hm,hink]
  have hEarlier : mid.val-core q.owner+1<eval₀.val-core q.owner+1 := by omega
  have hrow := literal_selected_earlier roster next address y z q.owner eval₀ H hH E k hg
    (eval₀.val-core q.owner+1) (mid.val-core q.owner+1) (axis 0) hEval hEarlier hRole (by
      intro l n V hr _
      obtain ⟨hl,ht,_,_⟩ := literal_tail_index roster core tails paint q.owner eval₀ l n V hr
      exact allTailFrame_covers q hq l ⟨hl,ht⟩)
  rwa [hk] at hrow

#print axioms unit_core_block_origin
#print axioms unit_tail_block_origin

#print axioms unit_core_or_plain_origin
#print axioms unit_earlier_origin
#print axioms unit_ordinary_origin
#print axioms physical_complement_gate
end
end RectangularH3.SmallWide.Split165
