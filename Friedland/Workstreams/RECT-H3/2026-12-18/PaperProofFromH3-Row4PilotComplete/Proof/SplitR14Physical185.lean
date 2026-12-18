import SplitR14PhysicalData185
import SplitReceiver1Origin167
import SplitFullChart165
import SplitUnitPhysicalAny168

namespace RectangularH3.SmallWide.Split185
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R14E11 := Fin 27 ⊕ Fin 13 ≃ Fin 40
def R14Free11 (E : R14E11) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val

def r14Core11 (E : R14E11) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 11)*H) k)) (labels y (lab roster 11))

abbrev R14E12 := Fin 26 ⊕ Fin 13 ≃ Fin 39
def R14Free12 (E : R14E12) : Prop := ∀ j : Fin 13, j.val<11 → (outPart E j).val=14+j.val

def r14Core12 (E : R14E12) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 12)*H) k)) (labels y (lab roster 12))

theorem r14_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E11 : R14E11) (E12 : R14E12) (hE11 : R14Free11 E11) (hE12 : R14Free12 E12)
    (i t k e : ℕ) (h : (R14Desc.combo i t k e).valid) :
    box (axis (14 : Fin 15)) (if i=11 then r14Core11 E11 (midRaw x) (Hc F x 12) ⟨k,h.2.1⟩
       else r14Core12 E12 (midRaw x) (Hc F x 13) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h0|h1⟩ := h
  · obtain ⟨rfl,ht,he,hb⟩ := h0
    let u : Fin (tails 11) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 11 (evalAt 11 (by decide) u) := by
      apply Fin.ext
      change e=434+(14+t)
      omega
    rw [if_pos rfl,he']
    exact fixed_tail_core_origin 11 14 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 12) (hF 12) E11 hE11 u ⟨k,hk⟩ htk
      (paint11_r14 _ (show 14+t<26 by omega) hb)
  · obtain ⟨rfl,ht,he,hb⟩ := h1
    let u : Fin (tails 12) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 12 (evalAt 12 (by decide) u) := by
      apply Fin.ext
      change e=474+(14+t)
      omega
    rw [if_neg (by decide : (12 : ℕ)≠11),he']
    exact fixed_tail_core_origin 12 14 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 13) (hF 13) E12 hE12 u ⟨k,hk⟩ htk
      (paint12_r14 _ (by
        intro hh
        have hh' := hh.2
        change (14688000 : ℕ).testBit (14+t)=true at hh'
        rw [hb] at hh'
        exact Bool.noConfusion hh'))

def r14PhysicalMidAt (E11 : R14E11) (E12 : R14E12) (F : Frames) (x : Params → ℂ) :
    (r : R14Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo i _ k _, h =>
    if i=11 then r14Core11 E11 (midRaw x) (Hc F x 12) ⟨k,h.2.1⟩
       else r14Core12 E12 (midRaw x) (Hc F x 13) ⟨k,h.2.1⟩

def r14PhysicalMid (E11 : R14E11) (E12 : R14E12) (F : Frames) (x : Params → ℂ)
    (s : Fin 38) (j : Fin 26) : Coords 66 :=
  r14PhysicalMidAt E11 E12 F x (r14PhysicalRow s j) (r14PhysicalRow_valid s j)

theorem r14_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E11 : R14E11) (E12 : R14E12) (hE11 : R14Free11 E11) (hE12 : R14Free12 E12)
    (r : R14Desc) (h : r.valid) :
    box (axis (14 : Fin 15)) (r14PhysicalMidAt E11 E12 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 14 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize14 h.2.2)
  | combo i t k e => exact r14_core_origin F x z hF E11 E12 hE11 hE12 i t k e h

/-- The 988 listed columns, including the 79 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r14_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E11 : R14E11) (E12 : R14E12) (hE11 : R14Free11 E11) (hE12 : R14Free12 E12)
    (s : Fin 38) (j : Fin 26) :
    box (axis (14 : Fin 15)) (r14PhysicalMid E11 E12 F x s j) (z (r14PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r14_descriptor_origin F x z hF hP E11 E12 hE11 hE12 _ (r14PhysicalRow_valid s j)

#print axioms r14_physical_origin

end
end RectangularH3.SmallWide.Split185
