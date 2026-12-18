import SplitUnitRules165
import SplitUnitOrigin165

namespace RectangularH3.SmallWide.Split165
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
noncomputable section

inductive RecognizedUnit (middle eval : ℕ) : Prop where
  | ordinary : middle=eval → RecognizedUnit middle eval
  | coreRow (q : CoreBand) (v : Fin (q.widthPred+1)) (j : Fin q.d) :
      (lab roster q.owner (coreSelected q v j)).val=middle →
      (lab roster q.owner (coreEval q v)).val=eval →
      paint q.owner (min (coreEval q v) (coreSelected q v j))=0 →
      RecognizedUnit middle eval
  | earlierRow (q : TailBand) (v : Fin (tails q.owner)) (j : Fin v.val) (hv : v.val≤q.d) :
      (lab roster q.owner (tailSelected q v j)).val=middle →
      (lab roster q.owner (tailEval q v)).val=eval →
      paint q.owner (tailSelected q v j)=0 →
      RecognizedUnit middle eval

theorem recognize_core (q : CoreBand) (hwidth : q.d=q.widthPred)
    (middle eval : ℕ)
    (hm : p q.owner+q.base≤middle ∧ middle<p q.owner+q.base+(q.widthPred+1))
    (he : p q.owner+q.base≤eval ∧ eval<p q.owner+q.base+(q.widthPred+1))
    (hne : middle≠eval)
    (hpaint : ∀ l : Fin (m q.owner), l.val=min middle eval-p q.owner → paint q.owner l=0) :
    RecognizedUnit middle eval := by
  let v : Fin (q.widthPred+1) := ⟨eval-(p q.owner+q.base),by omega⟩
  let j : Fin q.d := ⟨if middle<eval then middle-(p q.owner+q.base)
    else middle-(p q.owner+q.base)-1,by split <;> omega⟩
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

theorem recognize_tail (q : TailBand) (middle eval : ℕ)
    (hm : p q.owner+core q.owner≤middle) (hlt : middle<eval)
    (he : eval<p q.owner+core q.owner+tails q.owner)
    (hd : tails q.owner≤q.d)
    (hpaint : ∀ l : Fin (m q.owner), l.val=middle-p q.owner → paint q.owner l=0) :
    RecognizedUnit middle eval := by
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

theorem paint12_numeric (l : Fin (m 12)) (hl : l.val<25)
    (hb : (14688000 : ℕ).testBit l.val=true) : paint 12 l=0 := by
  apply Fin.ext
  change (12+2+(if l.val<25 ∧ (14688000 : ℕ).testBit l.val then 1 else 0)) % 15=0
  rw [if_pos ⟨hl,hb⟩]

theorem paint13_numeric (l : Fin (m 13)) (hb : (31465216 : ℕ).testBit l.val=false) : paint 13 l=0 := by
  apply Fin.ext
  change (13+2+(if l.val<25 ∧ (31465216 : ℕ).testBit l.val then 1 else 0)) % 15=0
  rw [if_neg (by simp [hb])]

theorem unitRule_recognized {middle eval : ℕ} (h : unitRule middle eval) :
    RecognizedUnit middle eval := by
  rcases h with h|h|h
  · exact .ordinary h
  · rcases h with ⟨hm,hm',he,he',hne,hb⟩|⟨hm,hlt,he,hb⟩
    · apply recognize_core lead12 (by decide) middle eval
        (by change 474≤middle ∧ middle<488; omega)
        (by change 474≤eval ∧ eval<488; omega) hne
      intro l hl
      change l.val=min middle eval-474 at hl
      exact paint12_numeric l (by omega) (hl.symm ▸ hb)
    · apply recognize_tail earlier12 middle eval
        (by change 488≤middle; omega) hlt (by change eval<499; omega) (by decide)
      intro l hl
      change l.val=middle-474 at hl
      exact paint12_numeric l (by omega) (hl.symm ▸ hb)
  · rcases h with ⟨hp,hne,hb⟩|⟨hm,hlt,he,hb⟩
    · rcases hp with ⟨hm,hm',he,he'⟩|⟨hm,hm',he,he'⟩
      · apply recognize_core lead13 (by decide) middle eval
          (by change 513≤middle ∧ middle<528; omega)
          (by change 513≤eval ∧ eval<528; omega) hne
        intro l hl
        change l.val=min middle eval-513 at hl
        exact paint13_numeric l (hl.symm ▸ hb)
      · apply recognize_core plain13 (by decide) middle eval
          (by change 538≤middle ∧ middle<553; omega)
          (by change 538≤eval ∧ eval<553; omega) hne
        intro l hl
        change l.val=min middle eval-513 at hl
        exact paint13_numeric l (hl.symm ▸ hb)
    · apply recognize_tail earlier13 middle eval
        (by change 528≤middle; omega) hlt (by change eval<538; omega) (by decide)
      intro l hl
      change l.val=middle-513 at hl
      exact paint13_numeric l (hl.symm ▸ hb)

#print axioms unitRule_recognized
end
end RectangularH3.SmallWide.Split165
