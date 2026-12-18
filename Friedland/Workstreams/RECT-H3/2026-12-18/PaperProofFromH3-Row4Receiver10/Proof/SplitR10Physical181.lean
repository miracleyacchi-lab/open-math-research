import SplitR10PhysicalData181
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split181
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R10E7 := Fin 27 ⊕ Fin 13 ≃ Fin 40
abbrev R10E8 := Fin 26 ⊕ Fin 13 ≃ Fin 39

def R10Free7 (E : R10E7) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val
def R10Free8 (E : R10E8) : Prop := ∀ j : Fin 13, (outPart E j).val=26+j.val

def r10Core7 (E : R10E7) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 7)*H) k)) (labels y (lab roster 7))

def r10Core8 (E : R10E8) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 26 (donorFrame E (labels y (lab roster 8)*H) k)) (labels y (lab roster 8))

theorem r10_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E7 : R10E7) (E8 : R10E8) (hE7 : R10Free7 E7) (hE8 : R10Free8 E8)
    (i t k e : ℕ) (h : (R10Desc.combo i t k e).valid) :
    box (axis (10 : Fin 15))
      (if i=7 then r10Core7 E7 (midRaw x) (Hc F x 8) ⟨k,h.2.1⟩
       else r10Core8 E8 (midRaw x) (Hc F x 9) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h1|h2⟩ := h
  · obtain ⟨rfl,ht,he,hb⟩ := h1
    let u : Fin (tails 7) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 7 (evalAt 7 (by decide) u) := by
      apply Fin.ext
      change e=276+(14+t)
      omega
    rw [if_pos rfl,he']
    exact fixed_tail_core_origin 7 10 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 8) (hF 8) E7 hE7 u ⟨k,hk⟩ htk
      (paint7_r10 _ (show 14+t<26 by omega) hb)
  · obtain ⟨rfl,he,hb⟩ := h2
    let u : Fin (tails 8) := ⟨t,by change t<13; omega⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 8 (evalAt 8 (by decide) u) := by
      apply Fin.ext
      change e=316+(26+t)
      omega
    rw [if_neg (by decide : (8 : ℕ)≠7),he']
    exact fixed_tail_core_origin 8 10 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 9) (hF 9) E8 (fun j _ => hE8 j) u ⟨k,hk⟩ htk
      (paint8_r10 _ (by
        intro hh
        have hh' := hh.2
        change (103079215104 : ℕ).testBit (26+t)=true at hh'
        rw [hb] at hh'
        exact Bool.noConfusion hh'))

def r10PhysicalMidAt (E7 : R10E7) (E8 : R10E8) (F : Frames) (x : Params → ℂ) :
    (r : R10Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo i _ k _, h =>
    if i=7 then r10Core7 E7 (midRaw x) (Hc F x 8) ⟨k,h.2.1⟩
    else r10Core8 E8 (midRaw x) (Hc F x 9) ⟨k,h.2.1⟩

def r10PhysicalMid (E7 : R10E7) (E8 : R10E8) (F : Frames) (x : Params → ℂ)
    (s : Fin 39) (j : Fin 27) : Coords 66 :=
  r10PhysicalMidAt E7 E8 F x (r10PhysicalRow s j) (r10PhysicalRow_valid s j)

theorem r10_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E7 : R10E7) (E8 : R10E8) (hE7 : R10Free7 E7) (hE8 : R10Free8 E8)
    (r : R10Desc) (h : r.valid) :
    box (axis (10 : Fin 15)) (r10PhysicalMidAt E7 E8 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 10 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize10 h.2.2)
  | combo i t k e => exact r10_core_origin F x z hF E7 E8 hE7 hE8 i t k e h

/-- The 1053 listed columns, including the 94 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r10_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E7 : R10E7) (E8 : R10E8) (hE7 : R10Free7 E7) (hE8 : R10Free8 E8)
    (s : Fin 39) (j : Fin 27) :
    box (axis (10 : Fin 15)) (r10PhysicalMid E7 E8 F x s j) (z (r10PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r10_descriptor_origin F x z hF hP E7 E8 hE7 hE8 _ (r10PhysicalRow_valid s j)

#print axioms r10_physical_origin
end
end RectangularH3.SmallWide.Split181
