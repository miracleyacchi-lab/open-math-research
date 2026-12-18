import SplitR8PhysicalData179
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split179
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R8E5 := Fin 27 ⊕ Fin 13 ≃ Fin 40
abbrev R8E6 := Fin 26 ⊕ Fin 13 ≃ Fin 39

def R8Free5 (E : R8E5) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val
def R8Free6 (E : R8E6) : Prop := ∀ j : Fin 13, (outPart E j).val=26+j.val

def r8Core5 (E : R8E5) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 5)*H) k)) (labels y (lab roster 5))

def r8Core6 (E : R8E6) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 26 (donorFrame E (labels y (lab roster 6)*H) k)) (labels y (lab roster 6))

theorem r8_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E5 : R8E5) (E6 : R8E6) (hE5 : R8Free5 E5) (hE6 : R8Free6 E6)
    (i t k e : ℕ) (h : (R8Desc.combo i t k e).valid) :
    box (axis (8 : Fin 15))
      (if i=5 then r8Core5 E5 (midRaw x) (Hc F x 6) ⟨k,h.2.1⟩
       else r8Core6 E6 (midRaw x) (Hc F x 7) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h1|h2⟩ := h
  · obtain ⟨rfl,ht,he,hb⟩ := h1
    let u : Fin (tails 5) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 5 (evalAt 5 (by decide) u) := by
      apply Fin.ext
      change e=197+(14+t)
      omega
    rw [if_pos rfl,he']
    exact fixed_tail_core_origin 5 8 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 6) (hF 6) E5 hE5 u ⟨k,hk⟩ htk
      (paint5_r8 _ (show 14+t<26 by omega) hb)
  · obtain ⟨rfl,he,hb⟩ := h2
    let u : Fin (tails 6) := ⟨t,by change t<13; omega⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 6 (evalAt 6 (by decide) u) := by
      apply Fin.ext
      change e=237+(26+t)
      omega
    rw [if_neg (by decide : (6 : ℕ)≠5),he']
    exact fixed_tail_core_origin 6 8 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 7) (hF 7) E6 (fun j _ => hE6 j) u ⟨k,hk⟩ htk
      (paint6_r8 _ (by
        intro hh
        have hh' := hh.2
        change (257698037760 : ℕ).testBit (26+t)=true at hh'
        rw [hb] at hh'
        exact Bool.noConfusion hh'))

def r8PhysicalMidAt (E5 : R8E5) (E6 : R8E6) (F : Frames) (x : Params → ℂ) :
    (r : R8Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo i _ k _, h =>
    if i=5 then r8Core5 E5 (midRaw x) (Hc F x 6) ⟨k,h.2.1⟩
    else r8Core6 E6 (midRaw x) (Hc F x 7) ⟨k,h.2.1⟩

def r8PhysicalMid (E5 : R8E5) (E6 : R8E6) (F : Frames) (x : Params → ℂ)
    (s : Fin 39) (j : Fin 27) : Coords 66 :=
  r8PhysicalMidAt E5 E6 F x (r8PhysicalRow s j) (r8PhysicalRow_valid s j)

theorem r8_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E5 : R8E5) (E6 : R8E6) (hE5 : R8Free5 E5) (hE6 : R8Free6 E6)
    (r : R8Desc) (h : r.valid) :
    box (axis (8 : Fin 15)) (r8PhysicalMidAt E5 E6 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 8 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize8 h.2.2)
  | combo i t k e => exact r8_core_origin F x z hF E5 E6 hE5 hE6 i t k e h

/-- The 1053 listed columns, including the 94 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r8_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E5 : R8E5) (E6 : R8E6) (hE5 : R8Free5 E5) (hE6 : R8Free6 E6)
    (s : Fin 39) (j : Fin 27) :
    box (axis (8 : Fin 15)) (r8PhysicalMid E5 E6 F x s j) (z (r8PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r8_descriptor_origin F x z hF hP E5 E6 hE5 hE6 _ (r8PhysicalRow_valid s j)

#print axioms r8_physical_origin
end
end RectangularH3.SmallWide.Split179
