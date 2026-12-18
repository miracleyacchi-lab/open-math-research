import SplitR6PhysicalData177
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split177
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R6E3 := Fin 27 ⊕ Fin 13 ≃ Fin 40
abbrev R6E4 := Fin 26 ⊕ Fin 13 ≃ Fin 39

def R6Free3 (E : R6E3) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val
def R6Free4 (E : R6E4) : Prop := ∀ j : Fin 13, (outPart E j).val=26+j.val

def r6Core3 (E : R6E3) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 3)*H) k)) (labels y (lab roster 3))

def r6Core4 (E : R6E4) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 26 (donorFrame E (labels y (lab roster 4)*H) k)) (labels y (lab roster 4))

theorem r6_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E3 : R6E3) (E4 : R6E4) (hE3 : R6Free3 E3) (hE4 : R6Free4 E4)
    (i t k e : ℕ) (h : (R6Desc.combo i t k e).valid) :
    box (axis (6 : Fin 15))
      (if i=3 then r6Core3 E3 (midRaw x) (Hc F x 4) ⟨k,h.2.1⟩
       else r6Core4 E4 (midRaw x) (Hc F x 5) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h1|h2⟩ := h
  · obtain ⟨rfl,ht,he,hb⟩ := h1
    let u : Fin (tails 3) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 3 (evalAt 3 (by decide) u) := by
      apply Fin.ext
      change e=118+(14+t)
      omega
    rw [if_pos rfl,he']
    exact fixed_tail_core_origin 3 6 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 4) (hF 4) E3 hE3 u ⟨k,hk⟩ htk
      (paint3_r6 _ (show 14+t<26 by omega) hb)
  · obtain ⟨rfl,he,hb⟩ := h2
    let u : Fin (tails 4) := ⟨t,by change t<13; omega⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 4 (evalAt 4 (by decide) u) := by
      apply Fin.ext
      change e=158+(26+t)
      omega
    rw [if_neg (by decide : (4 : ℕ)≠3),he']
    exact fixed_tail_core_origin 4 6 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 5) (hF 5) E4 (fun j _ => hE4 j) u ⟨k,hk⟩ htk
      (paint4_r6 _ (by
        intro hh
        have hh' := hh.2
        change (541165879296 : ℕ).testBit (26+t)=true at hh'
        rw [hb] at hh'
        exact Bool.noConfusion hh'))

def r6PhysicalMidAt (E3 : R6E3) (E4 : R6E4) (F : Frames) (x : Params → ℂ) :
    (r : R6Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo i _ k _, h =>
    if i=3 then r6Core3 E3 (midRaw x) (Hc F x 4) ⟨k,h.2.1⟩
    else r6Core4 E4 (midRaw x) (Hc F x 5) ⟨k,h.2.1⟩

def r6PhysicalMid (E3 : R6E3) (E4 : R6E4) (F : Frames) (x : Params → ℂ)
    (s : Fin 39) (j : Fin 27) : Coords 66 :=
  r6PhysicalMidAt E3 E4 F x (r6PhysicalRow s j) (r6PhysicalRow_valid s j)

theorem r6_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E3 : R6E3) (E4 : R6E4) (hE3 : R6Free3 E3) (hE4 : R6Free4 E4)
    (r : R6Desc) (h : r.valid) :
    box (axis (6 : Fin 15)) (r6PhysicalMidAt E3 E4 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 6 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize6 h.2.2)
  | combo i t k e => exact r6_core_origin F x z hF E3 E4 hE3 hE4 i t k e h

/-- The 1053 listed columns, including the 87 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r6_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E3 : R6E3) (E4 : R6E4) (hE3 : R6Free3 E3) (hE4 : R6Free4 E4)
    (s : Fin 39) (j : Fin 27) :
    box (axis (6 : Fin 15)) (r6PhysicalMid E3 E4 F x s j) (z (r6PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r6_descriptor_origin F x z hF hP E3 E4 hE3 hE4 _ (r6PhysicalRow_valid s j)

#print axioms r6_physical_origin
end
end RectangularH3.SmallWide.Split177
