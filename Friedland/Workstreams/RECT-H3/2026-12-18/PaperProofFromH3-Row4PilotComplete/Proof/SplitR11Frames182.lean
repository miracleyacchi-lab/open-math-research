import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split182
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R11Frame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R11NextFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66

def r11S9 (D : R11Frame) : R11Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide))

def r11S10 (D : R11Frame) : R11NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide))

theorem r11_s9_disj (D : R11Frame) (j k : Fin 26) : outPart (r11S9 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide)) j k

theorem r11_s10_disj (D : R11Frame) (j : Fin 27) (k : Fin 26) :
    outPart (r11S10 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide)) j k

def r11Frames (D : R11Frame) : Frames := fun g =>
  if h : g=11 then h.symm ▸ D
  else if h : g=9 then h.symm ▸ r11S9 D
  else if h : g=10 then h.symm ▸ r11S10 D
  else defaultFrame g

theorem r11_frames_nine (D : R11Frame) : r11Frames D 9 = r11S9 D := rfl
theorem r11_frames_ten (D : R11Frame) : r11Frames D 10 = r11S10 D := rfl
theorem r11_frames_eleven (D : R11Frame) : r11Frames D 11 = D := rfl

#print axioms r11_frames_eleven
end
end RectangularH3.SmallWide.Split182
