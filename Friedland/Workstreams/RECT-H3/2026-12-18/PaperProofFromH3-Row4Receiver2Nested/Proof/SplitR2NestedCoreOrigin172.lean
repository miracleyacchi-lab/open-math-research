import SplitR2NestedUnitOrigin172
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split171
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split167
noncomputable section

abbrev D0 := Fin 26 ⊕ Fin 13 ≃ Fin 39

def free0 (j : Fin 13) : Fin 39 := ⟨26+j.val,by have := j.isLt; omega⟩

theorem paint0_nested : ∀ t : Fin (tails 0), (t.val<6 ∨ t.val=11) →
    paint 0 (evalAt 0 (by decide) t)=2 := by decide +kernel

theorem paint14_nested : ∀ t : Fin (tails 14),
    (6≤t.val ∧ t.val≤8 ∨ 10≤t.val) → paint 14 (evalAt 14 (by decide) t)=2 := by decide +kernel

def r2_core0 (E : D0) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 26 (donorFrame E (labels y (lab roster 0)*H) k)) (labels y (lab roster 0))

def r2_core14 (E : D14) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 14)*H) k)) (labels y (lab roster 14))

theorem r2_core0_origin (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 26) ℂ) (hH : QuotientSplit (labels y (lab roster 1)) H)
    (E : D0) (hE : ∀ j,outPart E j=free0 j)
    (t : Fin (tails 0)) (ht : t.val<6 ∨ t.val=11)
    (j : Fin 13) (hj : t.val≤j.val) :
    box (axis (2:Fin 15)) (r2_core0 E y H j)
      (z (lab roster 0 (evalAt 0 (by decide) t))) ∈ sameRaw roster next address y z := by
  exact fixed_tail_core_origin 0 2 (d:=13) (by decide) (by decide) y z H hH E
    (fun j _ => congrArg Fin.val (hE j)) t j hj (paint0_nested t ht)

theorem r2_core14_origin (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 27) ℂ) (hH : QuotientSplit (labels y (lab roster 0)) H)
    (E : D14) (hE : ∀ j,outPart E j=free14 j)
    (t : Fin (tails 14)) (ht : 6≤t.val ∧ t.val≤8 ∨ 10≤t.val)
    (j : Fin 13) (hj : t.val≤j.val) :
    box (axis (2:Fin 15)) (r2_core14 E y H j)
      (z (lab roster 14 (evalAt 14 (by decide) t))) ∈ sameRaw roster next address y z :=
  fixed_tail_core_origin 14 2 (d:=13) (by decide) (by decide) y z H hH E
    (free14_places_tail E hE) t j hj (paint14_nested t ht)

#print axioms r2_core0_origin
#print axioms r2_core14_origin
end
end RectangularH3.SmallWide.Split171
