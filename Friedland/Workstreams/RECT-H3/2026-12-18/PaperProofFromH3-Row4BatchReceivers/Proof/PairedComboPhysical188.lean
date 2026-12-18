import PairedComboReadback187
import PairedOrdinaryFrames0187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

abbrev comboTail15 : TailBand 71 mass next coreWidth tailWidth :=
  ⟨15,16,by decide,by decide,by decide⟩

abbrev genericComboTail13 : TailBand 71 mass next coreWidth tailWidth :=
  ⟨13,15,by decide,by decide,by decide⟩
abbrev genericComboTail14 : TailBand 71 mass next coreWidth tailWidth :=
  ⟨14,16,by decide,by decide,by decide⟩

/-- Turn an exact frozen bank survivor into a genuine actual tangent row.
The same receiver chart is used for every seat. -/
theorem combo_from_labels188
    {u v o i nm : ℕ} (F : MidFrames 71 mass) (g : Fin 16)
    (q : TailBand 71 mass next coreWidth tailWidth)
    (hq : tailWidth q.owner≤q.d)
    (B : Labels 689 (mass q.owner) (mass (next q.owner)) nm o i)
    (hd : B.donor=lab roster q.owner) (hs : B.successor=lab roster (next q.owner))
    (S : Fin (mass (next q.owner)) ⊕ Fin (71-mass (next q.owner)) ≃ Fin 71)
    (hS : S=F (next q.owner))
    (E : FixedTailFrame q) (hE : TailAligned q E)
    (U : Fin u ↪ Fin (mass q.owner)) (V : Fin v ↪ Fin q.d)
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next F x)
    (ev : Fin 689) (j : Fin v) (t : Fin (tailWidth q.owner))
    (hslot : t.val≤(V j).val) (hev : ev.val=start q.owner+coreWidth q.owner+t.val)
    (hpaint : ink q.owner (tailEval q t)=g) :
    box (axis g)
      (fun k => eval x (nestedRow B S E U V (coreWidth q.owner) (.inl (.inr j)) k)) (z ev) ∈
        sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  let H := middleChart roster F x (next q.owner)
  have hh : H=literalHeadQuotient S (labels (middleRaw x) (lab roster (next q.owner))) := by
    change middleChart roster F x (next q.owner)=_
    have hl : (markRows (b:=71) (lab roster (next q.owner))).map (eval x) =
        labels (middleRaw x) (lab roster (next q.owner)) :=
      evalMarkRows (lab roster (next q.owner)) (middleRaw x)
    rw [middleChart,middlePoly,eval_polyHead,hl,hS]
  rw [fixed_core_nested_eval roster q B hd hs S E U V x H hh j]
  change box (axis g) (fixedCoreMid roster q E (middleRaw x) H (V j)) (z ev) ∈
    sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z
  refine fixed_tail_core_receipt_origin roster ink q hq g (start q.owner) (fun _ => rfl)
    (middleRaw x) z H (hx.1 (next q.owner)) E hE ev t.val (V j).val t.isLt
    (V j).isLt hslot hev ?_
  intro l hl
  have he : l=tailEval q t := Fin.ext hl
  rwa [he]


#print axioms combo_from_labels188
end
end RectangularH3.SmallWide.Paired186.Ordinary
