import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split184
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R13Frame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R13NextFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66

def r13S11 (D : R13Frame) : R13Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide))

def r13S12 (D : R13Frame) : R13NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide))

theorem r13_s11_disj (D : R13Frame) (j k : Fin 26) : outPart (r13S11 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide)) j k

theorem r13_s12_disj (D : R13Frame) (j : Fin 27) (k : Fin 26) :
    outPart (r13S12 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide)) j k

def r13Frames (D : R13Frame) : Frames := fun g =>
  if h : g=13 then h.symm ▸ D
  else if h : g=11 then h.symm ▸ r13S11 D
  else if h : g=12 then h.symm ▸ r13S12 D
  else defaultFrame g

theorem r13_frames_eleven (D : R13Frame) : r13Frames D 11 = r13S11 D := rfl
theorem r13_frames_twelve (D : R13Frame) : r13Frames D 12 = r13S12 D := rfl
theorem r13_frames_thirteen (D : R13Frame) : r13Frames D 13 = D := rfl

#print axioms r13_frames_thirteen
end
end RectangularH3.SmallWide.Split184
