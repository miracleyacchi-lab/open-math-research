import SplitFullChart165
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Split174
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split172
noncomputable section

abbrev R3Frame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev R3NextFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66

def r3S1 (D : R3Frame) : R3Frame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide))

def r3S2 (D : R3Frame) : R3NextFrame :=
  Classical.choose (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide))

theorem r3_s1_disj (D : R3Frame) (j k : Fin 26) : outPart (r3S1 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=40) (by decide) (by decide)) j k

theorem r3_s2_disj (D : R3Frame) (j : Fin 27) (k : Fin 26) :
    outPart (r3S2 D) j≠outPart D k :=
  Classical.choose_spec (choose_fixed_successor_frame (b:=66) (t:=40) D (s:=39) (by decide) (by decide)) j k

def r3Frames (D : R3Frame) : Frames := fun g =>
  if h : g=3 then h.symm ▸ D
  else if h : g=1 then h.symm ▸ r3S1 D
  else if h : g=2 then h.symm ▸ r3S2 D
  else defaultFrame g

theorem r3_frames_one (D : R3Frame) : r3Frames D 1 = r3S1 D := rfl
theorem r3_frames_two (D : R3Frame) : r3Frames D 2 = r3S2 D := rfl
theorem r3_frames_three (D : R3Frame) : r3Frames D 3 = D := rfl

/-- Quotient evaluation on the same raw middle marks, for every owner. -/
theorem common_Hc_eval (F : Frames) (x : Params → ℂ) (g : Fin 15) :
    Hc F x g = literalHeadQuotient (F g) (labels (midRaw x) (lab roster g)) := by
  unfold Hc Hp
  rw [eval_polyHead]
  congr 1
  exact evalMarkRows (lab roster g) (midRaw x)

#print axioms r3_s1_disj
#print axioms r3_s2_disj
#print axioms common_Hc_eval
end
end RectangularH3.SmallWide.Split174
