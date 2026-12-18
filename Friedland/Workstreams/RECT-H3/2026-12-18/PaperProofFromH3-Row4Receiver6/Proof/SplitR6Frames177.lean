import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split177
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R6Frame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R6NextFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66

def r6S4 (D : R6Frame) : R6Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=39) (by decide) (by decide))

def r6S5 (D : R6Frame) : R6NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=40) (by decide) (by decide))

def r6Frames (D : R6Frame) : Frames := fun g =>
  if h : g=6 then h.symm ▸ D
  else if h : g=4 then h.symm ▸ r6S4 D
  else if h : g=5 then h.symm ▸ r6S5 D
  else defaultFrame g

theorem r6_frames_four (D : R6Frame) : r6Frames D 4 = r6S4 D := rfl
theorem r6_frames_five (D : R6Frame) : r6Frames D 5 = r6S5 D := rfl
theorem r6_frames_six (D : R6Frame) : r6Frames D 6 = D := rfl

#print axioms r6_frames_six
end
end RectangularH3.SmallWide.Split177
