import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split185
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R14Frame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R14NextFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66

def r14S13 (D : R14Frame) : R14Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide))

def r14S12 (D : R14Frame) : R14NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide))

theorem r14_s13_disj (D : R14Frame) (j k : Fin 26) : outPart (r14S13 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide)) j k

theorem r14_s12_disj (D : R14Frame) (j : Fin 27) (k : Fin 26) :
    outPart (r14S12 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide)) j k

def r14Frames (D : R14Frame) : Frames := fun g =>
  if h : g=14 then h.symm ▸ D
  else if h : g=13 then h.symm ▸ r14S13 D
  else if h : g=12 then h.symm ▸ r14S12 D
  else defaultFrame g

theorem r14_frames_thirteen (D : R14Frame) : r14Frames D 13 = r14S13 D := rfl
theorem r14_frames_twelve (D : R14Frame) : r14Frames D 12 = r14S12 D := rfl
theorem r14_frames_fourteen (D : R14Frame) : r14Frames D 14 = D := rfl

#print axioms r14_frames_fourteen
end
end RectangularH3.SmallWide.Split185
