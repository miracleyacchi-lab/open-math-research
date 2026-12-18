import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split180
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R9Frame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R9NextFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66

def r9S7 (D : R9Frame) : R9Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide))

def r9S8 (D : R9Frame) : R9NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide))

theorem r9_s7_disj (D : R9Frame) (j k : Fin 26) : outPart (r9S7 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide)) j k

theorem r9_s8_disj (D : R9Frame) (j : Fin 27) (k : Fin 26) :
    outPart (r9S8 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide)) j k

def r9Frames (D : R9Frame) : Frames := fun g =>
  if h : g=9 then h.symm ▸ D
  else if h : g=7 then h.symm ▸ r9S7 D
  else if h : g=8 then h.symm ▸ r9S8 D
  else defaultFrame g

theorem r9_frames_seven (D : R9Frame) : r9Frames D 7 = r9S7 D := rfl
theorem r9_frames_eight (D : R9Frame) : r9Frames D 8 = r9S8 D := rfl
theorem r9_frames_nine (D : R9Frame) : r9Frames D 9 = D := rfl

#print axioms r9_frames_nine
end
end RectangularH3.SmallWide.Split180
