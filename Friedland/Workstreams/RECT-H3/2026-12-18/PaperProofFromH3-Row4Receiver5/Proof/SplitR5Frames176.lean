import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split176
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R5Frame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R5NextFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66

def r5S3 (D : R5Frame) : R5Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide))

def r5S4 (D : R5Frame) : R5NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide))

theorem r5_s3_disj (D : R5Frame) (j k : Fin 26) : outPart (r5S3 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide)) j k

theorem r5_s4_disj (D : R5Frame) (j : Fin 27) (k : Fin 26) :
    outPart (r5S4 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide)) j k

def r5Frames (D : R5Frame) : Frames := fun g =>
  if h : g=5 then h.symm ▸ D
  else if h : g=3 then h.symm ▸ r5S3 D
  else if h : g=4 then h.symm ▸ r5S4 D
  else defaultFrame g

theorem r5_frames_three (D : R5Frame) : r5Frames D 3 = r5S3 D := rfl
theorem r5_frames_four (D : R5Frame) : r5Frames D 4 = r5S4 D := rfl
theorem r5_frames_five (D : R5Frame) : r5Frames D 5 = D := rfl

#print axioms r5_frames_five
end
end RectangularH3.SmallWide.Split176
