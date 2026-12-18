import SplitR13PhysicalData184
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split184
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R13E11 := Fin 27 ⊕ Fin 13 ≃ Fin 40
def R13Free11 (E : R13E11) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val

def r13Core11 (E : R13E11) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 11)*H) k)) (labels y (lab roster 11))

theorem r13_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E11 : R13E11) (hE11 : R13Free11 E11)
    (i t k e : ℕ) (h : (R13Desc.combo i t k e).valid) :
    box (axis (13 : Fin 15)) (r13Core11 E11 (midRaw x) (Hc F x 12) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h0⟩ := h
  obtain ⟨rfl,ht,he,hb⟩ := h0
  let u : Fin (tails 11) := ⟨t,ht⟩
  have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 11 (evalAt 11 (by decide) u) := by
    apply Fin.ext
    change e=434+(14+t)
    omega
  rw [he']
  exact fixed_tail_core_origin 11 13 (d:=13) (by decide) (by decide)
    (midRaw x) z (Hc F x 12) (hF 12) E11 hE11 u ⟨k,hk⟩ htk
    (paint11_r13 _ (by
      intro hh
      have hh' := hh.2
      change (41950208 : ℕ).testBit (14+t)=true at hh'
      rw [hb] at hh'
      exact Bool.noConfusion hh'))

def r13PhysicalMidAt (E11 : R13E11) (F : Frames) (x : Params → ℂ) :
    (r : R13Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo _ _ k _, h =>
    r13Core11 E11 (midRaw x) (Hc F x 12) ⟨k,h.2.1⟩

def r13PhysicalMid (E11 : R13E11) (F : Frames) (x : Params → ℂ)
    (s : Fin 39) (j : Fin 26) : Coords 66 :=
  r13PhysicalMidAt E11 F x (r13PhysicalRow s j) (r13PhysicalRow_valid s j)

theorem r13_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E11 : R13E11) (hE11 : R13Free11 E11)
    (r : R13Desc) (h : r.valid) :
    box (axis (13 : Fin 15)) (r13PhysicalMidAt E11 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 13 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize13 h.2.2)
  | combo i t k e => exact r13_core_origin F x z hF E11 hE11 i t k e h

/-- The 1014 listed columns, including the 84 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r13_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E11 : R13E11) (hE11 : R13Free11 E11)
    (s : Fin 39) (j : Fin 26) :
    box (axis (13 : Fin 15)) (r13PhysicalMid E11 F x s j) (z (r13PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r13_descriptor_origin F x z hF hP E11 hE11 _ (r13PhysicalRow_valid s j)

#print axioms r13_physical_origin

end
end RectangularH3.SmallWide.Split184
