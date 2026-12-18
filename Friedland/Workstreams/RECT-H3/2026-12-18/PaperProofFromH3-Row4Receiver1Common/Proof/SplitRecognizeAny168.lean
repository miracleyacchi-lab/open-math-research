import SplitUnitAnyReceiver168

namespace RectangularH3.SmallWide.Split168
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
noncomputable section

inductive RecognizedUnit (g : Fin 15) (middle eval : ℕ) : Prop where
  | ordinary : middle=eval → RecognizedUnit g middle eval
  | coreRow (q : CoreBand) (v : Fin (q.widthPred+1)) (j : Fin q.d) :
      (lab roster q.owner (coreSelected q v j)).val=middle →
      (lab roster q.owner (coreEval q v)).val=eval →
      paint q.owner (min (coreEval q v) (coreSelected q v j))=g →
      RecognizedUnit g middle eval
  | earlierRow (q : TailBand) (v : Fin (tails q.owner)) (j : Fin v.val) (hv : v.val≤q.d) :
      (lab roster q.owner (tailSelected q v j)).val=middle →
      (lab roster q.owner (tailEval q v)).val=eval →
      paint q.owner (tailSelected q v j)=g →
      RecognizedUnit g middle eval

theorem recognize_core (g : Fin 15) (q : CoreBand)
    (middle eval : ℕ)
    (hm : p q.owner+q.base≤middle ∧ middle<p q.owner+q.base+(q.widthPred+1))
    (he : p q.owner+q.base≤eval ∧ eval<p q.owner+q.base+(q.widthPred+1))
    (hne : middle≠eval)
    (hsel : (if middle<eval then middle-(p q.owner+q.base)
      else middle-(p q.owner+q.base)-1) < q.d)
    (hpaint : ∀ l : Fin (m q.owner), l.val=min middle eval-p q.owner → paint q.owner l=g) :
    RecognizedUnit g middle eval := by
  let v : Fin (q.widthPred+1) := ⟨eval-(p q.owner+q.base),by omega⟩
  let j : Fin q.d := ⟨if middle<eval then middle-(p q.owner+q.base)
    else middle-(p q.owner+q.base)-1,hsel⟩
  have hv : (coreEval q v).val=eval-p q.owner := by
    change q.base+(eval-(p q.owner+q.base))=_
    omega
  have hj : (coreSelected q v j).val=middle-p q.owner := by
    rw [coreSelected_val]
    change q.base+(if (if middle<eval then middle-(p q.owner+q.base) else middle-(p q.owner+q.base)-1)
       < eval-(p q.owner+q.base) then (if middle<eval then middle-(p q.owner+q.base) else middle-(p q.owner+q.base)-1)
       else (if middle<eval then middle-(p q.owner+q.base) else middle-(p q.owner+q.base)-1)+1)=_
    split <;> split <;> omega
  refine .coreRow q v j ?_ ?_ (hpaint _ ?_)
  · change (roster ⟨q.owner,coreSelected q v j⟩).val=_
    rw [roster_number,hj]; omega
  · change (roster ⟨q.owner,coreEval q v⟩).val=_
    rw [roster_number,hv]; omega
  · by_cases hle : coreEval q v ≤ coreSelected q v j
    · have h' : (coreEval q v).val ≤ (coreSelected q v j).val := hle
      rw [min_eq_left hle,hv]
      rw [hv,hj] at h'
      rw [min_eq_right (show eval≤middle by omega)]
    · have hlt : (coreSelected q v j).val ≤ (coreEval q v).val := le_of_not_ge hle
      rw [min_eq_right (le_of_not_ge hle),hj]
      rw [hv,hj] at hlt
      rw [min_eq_left (show middle≤eval by omega)]

theorem recognize_tail (g : Fin 15) (q : TailBand) (middle eval : ℕ)
    (hm : p q.owner+core q.owner≤middle) (hlt : middle<eval)
    (he : eval<p q.owner+core q.owner+tails q.owner)
    (hd : tails q.owner≤q.d)
    (hpaint : ∀ l : Fin (m q.owner), l.val=middle-p q.owner → paint q.owner l=g) :
    RecognizedUnit g middle eval := by
  let v : Fin (tails q.owner) := ⟨eval-(p q.owner+core q.owner),by omega⟩
  let j : Fin v.val := ⟨middle-(p q.owner+core q.owner),by change _ < eval-(p q.owner+core q.owner); omega⟩
  have hj : (tailSelected q v j).val=middle-p q.owner := by
    change core q.owner+(middle-(p q.owner+core q.owner))=_
    omega
  have hv : (tailEval q v).val=eval-p q.owner := by
    change core q.owner+(eval-(p q.owner+core q.owner))=_
    omega
  refine .earlierRow q v j (Nat.le_trans v.isLt.le hd) ?_ ?_ (hpaint _ hj)
  · change (roster ⟨q.owner,tailSelected q v j⟩).val=_
    rw [roster_number,hj]; omega
  · change (roster ⟨q.owner,tailEval q v⟩).val=_
    rw [roster_number,hv]; omega

#print axioms recognize_core
#print axioms recognize_tail
end
end RectangularH3.SmallWide.Split168
