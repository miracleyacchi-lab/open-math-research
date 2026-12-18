import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split178
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R7Frame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R7NextFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66

def r7S5 (D : R7Frame) : R7Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide))

def r7S6 (D : R7Frame) : R7NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide))

theorem r7_s5_disj (D : R7Frame) (j k : Fin 26) : outPart (r7S5 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide)) j k

theorem r7_s6_disj (D : R7Frame) (j : Fin 27) (k : Fin 26) :
    outPart (r7S6 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide)) j k

def r7Frames (D : R7Frame) : Frames := fun g =>
  if h : g=7 then h.symm ▸ D
  else if h : g=5 then h.symm ▸ r7S5 D
  else if h : g=6 then h.symm ▸ r7S6 D
  else defaultFrame g

theorem r7_frames_five (D : R7Frame) : r7Frames D 5 = r7S5 D := rfl
theorem r7_frames_six (D : R7Frame) : r7Frames D 6 = r7S6 D := rfl
theorem r7_frames_seven (D : R7Frame) : r7Frames D 7 = D := rfl

#print axioms r7_frames_seven
end
end RectangularH3.SmallWide.Split178
