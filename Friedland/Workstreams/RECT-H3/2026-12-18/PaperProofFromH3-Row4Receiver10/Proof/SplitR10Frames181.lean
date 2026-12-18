import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split181
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R10Frame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R10NextFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66

def r10S8 (D : R10Frame) : R10Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=39) (by decide) (by decide))

def r10S9 (D : R10Frame) : R10NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=40) (by decide) (by decide))

def r10Frames (D : R10Frame) : Frames := fun g =>
  if h : g=10 then h.symm ▸ D
  else if h : g=8 then h.symm ▸ r10S8 D
  else if h : g=9 then h.symm ▸ r10S9 D
  else defaultFrame g

theorem r10_frames_eight (D : R10Frame) : r10Frames D 8 = r10S8 D := rfl
theorem r10_frames_nine (D : R10Frame) : r10Frames D 9 = r10S9 D := rfl
theorem r10_frames_ten (D : R10Frame) : r10Frames D 10 = D := rfl

#print axioms r10_frames_ten
end
end RectangularH3.SmallWide.Split181
