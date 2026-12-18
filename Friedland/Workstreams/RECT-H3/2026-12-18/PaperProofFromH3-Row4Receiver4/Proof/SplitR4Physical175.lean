import SplitR4PhysicalData175
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split175
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R4E1 := Fin 27 ⊕ Fin 13 ≃ Fin 40
abbrev R4E2 := Fin 26 ⊕ Fin 13 ≃ Fin 39

def R4Free1 (E : R4E1) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val
def R4Free2 (E : R4E2) : Prop := ∀ j : Fin 13, (outPart E j).val=26+j.val

def r4Core1 (E : R4E1) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 1)*H) k)) (labels y (lab roster 1))

def r4Core2 (E : R4E2) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 26 (donorFrame E (labels y (lab roster 2)*H) k)) (labels y (lab roster 2))

theorem r4_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E1 : R4E1) (E2 : R4E2) (hE1 : R4Free1 E1) (hE2 : R4Free2 E2)
    (i t k e : ℕ) (h : (R4Desc.combo i t k e).valid) :
    box (axis (4 : Fin 15))
      (if i=1 then r4Core1 E1 (midRaw x) (Hc F x 2) ⟨k,h.2.1⟩
       else r4Core2 E2 (midRaw x) (Hc F x 3) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h1|h2⟩ := h
  · obtain ⟨rfl,ht,he,hb⟩ := h1
    let u : Fin (tails 1) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 1 (evalAt 1 (by decide) u) := by
      apply Fin.ext
      change e=39+(14+t)
      omega
    rw [if_pos rfl,he']
    exact fixed_tail_core_origin 1 4 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 2) (hF 2) E1 hE1 u ⟨k,hk⟩ htk
      (paint1_r4 _ (show 14+t<26 by omega) hb)
  · obtain ⟨rfl,he,hb⟩ := h2
    let u : Fin (tails 2) := ⟨t,by change t<13; omega⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 2 (evalAt 2 (by decide) u) := by
      apply Fin.ext
      change e=79+(26+t)
      omega
    rw [if_neg (by decide : (2 : ℕ)≠1),he']
    exact fixed_tail_core_origin 2 4 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 3) (hF 3) E2 (fun j _ => hE2 j) u ⟨k,hk⟩ htk
      (paint2_r4 _ (by
        intro hh
        have hh' := hh.2
        change (270582939648 : ℕ).testBit (26+t)=true at hh'
        rw [hb] at hh'
        exact Bool.noConfusion hh'))

def r4PhysicalMidAt (E1 : R4E1) (E2 : R4E2) (F : Frames) (x : Params → ℂ) :
    (r : R4Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo i _ k _, h =>
    if i=1 then r4Core1 E1 (midRaw x) (Hc F x 2) ⟨k,h.2.1⟩
    else r4Core2 E2 (midRaw x) (Hc F x 3) ⟨k,h.2.1⟩

def r4PhysicalMid (E1 : R4E1) (E2 : R4E2) (F : Frames) (x : Params → ℂ)
    (s : Fin 39) (j : Fin 27) : Coords 66 :=
  r4PhysicalMidAt E1 E2 F x (r4PhysicalRow s j) (r4PhysicalRow_valid s j)

theorem r4_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E1 : R4E1) (E2 : R4E2) (hE1 : R4Free1 E1) (hE2 : R4Free2 E2)
    (r : R4Desc) (h : r.valid) :
    box (axis (4 : Fin 15)) (r4PhysicalMidAt E1 E2 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 4 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize4 h.2.2)
  | combo i t k e => exact r4_core_origin F x z hF E1 E2 hE1 hE2 i t k e h

/-- The 1053 listed columns, including the 88 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r4_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E1 : R4E1) (E2 : R4E2) (hE1 : R4Free1 E1) (hE2 : R4Free2 E2)
    (s : Fin 39) (j : Fin 27) :
    box (axis (4 : Fin 15)) (r4PhysicalMid E1 E2 F x s j) (z (r4PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r4_descriptor_origin F x z hF hP E1 E2 hE1 hE2 _ (r4PhysicalRow_valid s j)

#print axioms r4_physical_origin
end
end RectangularH3.SmallWide.Split175
