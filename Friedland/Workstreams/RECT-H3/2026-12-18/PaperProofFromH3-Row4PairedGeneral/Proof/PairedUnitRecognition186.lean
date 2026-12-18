import PairedUnitOrigin186

namespace RectangularH3.SmallWide.Paired186
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
noncomputable section

variable {a b r : ℕ} {M W T : Fin a → ℕ} {next : Equiv.Perm (Fin a)}
variable (R : (Σ i, Fin (M i)) ≃ Fin r) (P : ∀ i, Fin (M i) → Fin a)
variable (start : Fin a → ℕ) (hLabel : ∀ i (l : Fin (M i)), (lab R i l).val=start i+l.val)

include hLabel

/-- Decode any numeric leading/plain selection receipt into typed
physical mark labels. The cutoff is the selected derivative count d,
not a presumed band width. -/
theorem unit_recognize_core (g : Fin a) (q : CoreBand b M next W T)
    (middle eval : Fin r)
    (hm : start q.owner+q.base≤middle.val ∧ middle.val<start q.owner+q.base+(q.widthPred+1))
    (he : start q.owner+q.base≤eval.val ∧ eval.val<start q.owner+q.base+(q.widthPred+1))
    (hne : middle.val≠eval.val)
    (hsel : (if middle.val<eval.val then middle.val-(start q.owner+q.base)
      else middle.val-(start q.owner+q.base)-1) < q.d)
    (hpaint : ∀ l : Fin (M q.owner), l.val=min middle.val eval.val-start q.owner → P q.owner l=g) :
    UnitOrigin (b:=b) (next:=next) (W:=W) (T:=T) R P g middle eval := by
  let v : Fin (q.widthPred+1) := ⟨eval.val-(start q.owner+q.base),by omega⟩
  let j : Fin q.d := ⟨if middle.val<eval.val then middle.val-(start q.owner+q.base)
    else middle.val-(start q.owner+q.base)-1,hsel⟩
  have hv : (coreEval q v).val=eval.val-start q.owner := by
    change q.base+(eval.val-(start q.owner+q.base))=_
    omega
  have hj : (coreSelected q v j).val=middle.val-start q.owner := by
    rw [coreSelected_val]
    change q.base+(if (if middle.val<eval.val then middle.val-(start q.owner+q.base)
      else middle.val-(start q.owner+q.base)-1) < eval.val-(start q.owner+q.base)
      then (if middle.val<eval.val then middle.val-(start q.owner+q.base)
      else middle.val-(start q.owner+q.base)-1)
      else (if middle.val<eval.val then middle.val-(start q.owner+q.base)
      else middle.val-(start q.owner+q.base)-1)+1)=_
    split <;> split <;> omega
  have hm' : lab R q.owner (coreSelected q v j)=middle := by
    apply Fin.ext
    rw [hLabel,hj]
    omega
  have he' : lab R q.owner (coreEval q v)=eval := by
    apply Fin.ext
    rw [hLabel,hv]
    omega
  have hp : P q.owner (min (coreEval q v) (coreSelected q v j))=g := by
    apply hpaint
    by_cases hle : coreEval q v ≤ coreSelected q v j
    · have h' : (coreEval q v).val ≤ (coreSelected q v j).val := hle
      rw [min_eq_left hle,hv]
      rw [hv,hj] at h'
      rw [min_eq_right (show eval.val≤middle.val by omega)]
    · have hlt : (coreSelected q v j).val ≤ (coreEval q v).val := le_of_not_ge hle
      rw [min_eq_right (le_of_not_ge hle),hj]
      rw [hv,hj] at hlt
      rw [min_eq_left (show middle.val≤eval.val by omega)]
  rw [←hm',←he']
  exact .coreRow g q v j hp

theorem unit_recognize_tail (g : Fin a) (q : TailBand b M next W T)
    (middle eval : Fin r)
    (hm : start q.owner+W q.owner≤middle.val) (hlt : middle.val<eval.val)
    (he : eval.val<start q.owner+W q.owner+T q.owner)
    (hd : T q.owner≤q.d)
    (hpaint : ∀ l : Fin (M q.owner), l.val=middle.val-start q.owner → P q.owner l=g) :
    UnitOrigin (b:=b) (next:=next) (W:=W) (T:=T) R P g middle eval := by
  let v : Fin (T q.owner) := ⟨eval.val-(start q.owner+W q.owner),by omega⟩
  let j : Fin v.val := ⟨middle.val-(start q.owner+W q.owner),by
    change _ < eval.val-(start q.owner+W q.owner)
    omega⟩
  have hj : (tailSelected q v j).val=middle.val-start q.owner := by
    change W q.owner+(middle.val-(start q.owner+W q.owner))=_
    omega
  have hv : (tailEval q v).val=eval.val-start q.owner := by
    change W q.owner+(eval.val-(start q.owner+W q.owner))=_
    omega
  have hm' : lab R q.owner (tailSelected q v j)=middle := by
    apply Fin.ext
    rw [hLabel,hj]
    omega
  have he' : lab R q.owner (tailEval q v)=eval := by
    apply Fin.ext
    rw [hLabel,hv]
    omega
  rw [←hm',←he']
  exact .earlierRow g q v j (v.isLt.le.trans hd) (hpaint _ hj)

#print axioms unit_recognize_core
#print axioms unit_recognize_tail
end
end RectangularH3.SmallWide.Paired186
