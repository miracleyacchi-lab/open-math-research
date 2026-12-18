import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split183
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R12Frame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev R12NextFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66

def r12S10 (D : R12Frame) : R12Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=39) (by decide) (by decide))

def r12S11 (D : R12Frame) : R12NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=39) D (s:=40) (by decide) (by decide))

def r12Frames (D : R12Frame) : Frames := fun g =>
  if h : g=12 then h.symm ▸ D
  else if h : g=10 then h.symm ▸ r12S10 D
  else if h : g=11 then h.symm ▸ r12S11 D
  else defaultFrame g

theorem r12_frames_ten (D : R12Frame) : r12Frames D 10 = r12S10 D := rfl
theorem r12_frames_eleven (D : R12Frame) : r12Frames D 11 = r12S11 D := rfl
theorem r12_frames_twelve (D : R12Frame) : r12Frames D 12 = D := rfl

#print axioms r12_frames_twelve
end
end RectangularH3.SmallWide.Split183
