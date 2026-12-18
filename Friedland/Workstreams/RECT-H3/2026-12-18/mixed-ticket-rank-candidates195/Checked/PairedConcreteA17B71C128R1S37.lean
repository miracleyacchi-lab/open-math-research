import PairedConcreteOverlap194
import PairedParkMiller194
import PairedExceptionalCloseA17B71C128R1

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.RepChart153
noncomputable section

def pure (i : Fin 26) : Fin 722 :=
  (#[721,708,709,710,711,712,713,714,719,677,671,672,673,674,675,676,548,549,550,551,552,553,554,555,556,557] : Array (Fin 722))[i.val]!
abbrev order : Fin 29 ≃ Fin 26 ⊕ (Fin 1 ⊕ Fin 2) where
  toFun i := (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inr (.inl 0),.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr (.inr 0),.inr (.inr 1),.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25] : Array (Fin 26 ⊕ (Fin 1 ⊕ Fin 2)))[i.val]!
  invFun i := match i with
    | .inl j => (#[0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,19,20,21,22,23,24,25,26,27,28] : Array (Fin 29))[j.val]!
    | .inr (.inl j) => (#[9] : Array (Fin 29))[j.val]!
    | .inr (.inr j) => (#[17,18] : Array (Fin 29))[j.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def tail₁ : Fin (tailWidth 16) := ⟨13,by decide +kernel⟩
def tail₂ : Fin (tailWidth 15) := ⟨12,by decide +kernel⟩
abbrev chart₁ : TicketChart 722 71 1 :=
  catalogTicketChart194 roster next 16 tail₁ 1 (massFits _) (tailFit _) (by decide +kernel)
abbrev chart₂ : TicketChart 722 71 2 :=
  catalogTicketChart194 roster next 15 tail₂ 2 (massFits _) (tailFit _) (by decide +kernel)

abbrev point := catalogIntegerRaw194 722 71 1
abbrev Rank : Prop :=
  let y := point.map (Int.castRingHom (ZMod 65521))
  (twoTicketSeat y (lab roster 1) (frameR1 1).symm pure
    (chart₁.eval y) (chart₂.eval y) order).det ≠ 0

theorem evalFirst (col : Fin 29) (i : Fin 1) (hh : order col = .inr (.inl i)) :
    mark (37 : Fin 44) col = lab roster 16 (tailTicketEvaluation (tailFit 16) tail₁) := by
  have read : ∀ col i, order col = .inr (.inl i) → (thirdLabels (37 : Fin 44))[col.val]! = 721 :=
    by decide +kernel
  apply Fin.ext
  rw [mark_readback, read col i hh, label_readback]
  decide +kernel

theorem evalSecond (col : Fin 29) (i : Fin 2) (hh : order col = .inr (.inr i)) :
    mark (37 : Fin 44) col = lab roster 15 (tailTicketEvaluation (tailFit 15) tail₂) := by
  have read : ∀ col i, order col = .inr (.inr i) → (thirdLabels (37 : Fin 44))[col.val]! = 677 :=
    by decide +kernel
  apply Fin.ext
  rw [mark_readback, read col i hh, label_readback]
  decide +kernel

theorem tagPure (col : Fin 29) (i : Fin 26) (hh : order col = .inl i) :
    rawTag (37 : Fin 44) col = some (pure i) := by
  have read : ∀ col i, order col = .inl i → (rawLabels (37 : Fin 44))[col.val]! = some (pure i).val :=
    by decide +kernel
  apply Option.map_injective (fun _ _ he => Fin.ext he)
  exact (rawBands.tag_value 1 rawLabels thirdLabels (by decide) rawChecks thirdLength
    (37 : Fin 44) col).trans (read col i hh)

set_option maxRecDepth 2048 in
def physical_of_rank (hr : Rank) :
    PhysicalMiddleSeat (c:=128) roster next
      (withSplitAddress roster coreWidth tailWidth ink) frameR1
      (1 : Fin 17) (mark 37) := by
  refine concreteOverlap194 (g:=(1 : Fin 17)) (k₁:=1) (k₂:=2) roster next ink frameR1 16 15 tail₁ tail₂
    (massFits _) (massFits _) (tailFit _) (tailFit _) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pure order (mark 37)
    evalFirst evalSecond ?_ point hr
  intro x z hx col i he
  exact raw_origin frameR1 x z hx 37 col (tagPure col i he)

#print axioms physical_of_rank
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37
