import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split179
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R8Frame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R8NextFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66

def r8S6 (D : R8Frame) : R8Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=39) (by decide) (by decide))

def r8S7 (D : R8Frame) : R8NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=40) (by decide) (by decide))

def r8Frames (D : R8Frame) : Frames := fun g =>
  if h : g=8 then h.symm ▸ D
  else if h : g=6 then h.symm ▸ r8S6 D
  else if h : g=7 then h.symm ▸ r8S7 D
  else defaultFrame g

theorem r8_frames_six (D : R8Frame) : r8Frames D 6 = r8S6 D := rfl
theorem r8_frames_seven (D : R8Frame) : r8Frames D 7 = r8S7 D := rfl
theorem r8_frames_eight (D : R8Frame) : r8Frames D 8 = D := rfl

#print axioms r8_frames_eight
end
end RectangularH3.SmallWide.Split179
