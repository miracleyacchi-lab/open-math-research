import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split175
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R4Frame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R4NextFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66

def r4S2 (D : R4Frame) : R4Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=39) (by decide) (by decide))

def r4S3 (D : R4Frame) : R4NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=40) (by decide) (by decide))

def r4Frames (D : R4Frame) : Frames := fun g =>
  if h : g=4 then h.symm ▸ D
  else if h : g=2 then h.symm ▸ r4S2 D
  else if h : g=3 then h.symm ▸ r4S3 D
  else defaultFrame g

theorem r4_frames_two (D : R4Frame) : r4Frames D 2 = r4S2 D := rfl
theorem r4_frames_three (D : R4Frame) : r4Frames D 3 = r4S3 D := rfl
theorem r4_frames_four (D : R4Frame) : r4Frames D 4 = D := rfl

#print axioms r4_frames_four
end
end RectangularH3.SmallWide.Split175
