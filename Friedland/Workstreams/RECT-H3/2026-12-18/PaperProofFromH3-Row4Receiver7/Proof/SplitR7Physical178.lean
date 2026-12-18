import SplitR7PhysicalData178
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split178
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R7E4 := Fin 26 ⊕ Fin 13 ≃ Fin 39
abbrev R7E5 := Fin 27 ⊕ Fin 13 ≃ Fin 40

def R7Free4 (E : R7E4) : Prop := ∀ j : Fin 13, (outPart E j).val=26+j.val
def R7Free5 (E : R7E5) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val

def r7Core4 (E : R7E4) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 26 (donorFrame E (labels y (lab roster 4)*H) k)) (labels y (lab roster 4))

def r7Core5 (E : R7E5) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 5)*H) k)) (labels y (lab roster 5))

theorem r7_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E4 : R7E4) (E5 : R7E5) (hE4 : R7Free4 E4) (hE5 : R7Free5 E5)
    (i t k e : ℕ) (h : (R7Desc.combo i t k e).valid) :
    box (axis (7 : Fin 15))
      (if i=4 then r7Core4 E4 (midRaw x) (Hc F x 5) ⟨k,h.2.1⟩
       else r7Core5 E5 (midRaw x) (Hc F x 6) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h0|h1⟩ := h
  · obtain ⟨rfl,he,hb⟩ := h0
    let u : Fin (tails 4) := ⟨t,by change t<13; omega⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 4 (evalAt 4 (by decide) u) := by
      apply Fin.ext
      change e=158+(26+t)
      omega
    rw [if_pos rfl,he']
    exact fixed_tail_core_origin 4 7 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 5) (hF 5) E4 (fun j _ => hE4 j) u ⟨k,hk⟩ htk (paint4_r7 _ hb)
  · obtain ⟨rfl,ht,he,hb⟩ := h1
    let u : Fin (tails 5) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 5 (evalAt 5 (by decide) u) := by
      apply Fin.ext
      change e=197+(14+t)
      omega
    rw [if_neg (by decide : (5 : ℕ)≠4),he']
    exact fixed_tail_core_origin 5 7 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 6) (hF 6) E5 hE5 u ⟨k,hk⟩ htk
      (paint5_r7 _ (by
        intro hh
        have hh' := hh.2
        change (48242432 : ℕ).testBit (14+t)=true at hh'
        rw [hb] at hh'
        exact Bool.noConfusion hh'))

def r7PhysicalMidAt (E4 : R7E4) (E5 : R7E5) (F : Frames) (x : Params → ℂ) :
    (r : R7Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo i _ k _, h =>
    if i=4 then r7Core4 E4 (midRaw x) (Hc F x 5) ⟨k,h.2.1⟩
    else r7Core5 E5 (midRaw x) (Hc F x 6) ⟨k,h.2.1⟩

def r7PhysicalMid (E4 : R7E4) (E5 : R7E5) (F : Frames) (x : Params → ℂ)
    (s : Fin 39) (j : Fin 26) : Coords 66 :=
  r7PhysicalMidAt E4 E5 F x (r7PhysicalRow s j) (r7PhysicalRow_valid s j)

theorem r7_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E4 : R7E4) (E5 : R7E5) (hE4 : R7Free4 E4) (hE5 : R7Free5 E5)
    (r : R7Desc) (h : r.valid) :
    box (axis (7 : Fin 15)) (r7PhysicalMidAt E4 E5 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 7 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize7 h.2.2)
  | combo i t k e => exact r7_core_origin F x z hF E4 E5 hE4 hE5 i t k e h

/-- The 1014 listed columns, including the 94 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r7_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E4 : R7E4) (E5 : R7E5) (hE4 : R7Free4 E4) (hE5 : R7Free5 E5)
    (s : Fin 39) (j : Fin 26) :
    box (axis (7 : Fin 15)) (r7PhysicalMid E4 E5 F x s j) (z (r7PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r7_descriptor_origin F x z hF hP E4 E5 hE4 hE5 _ (r7PhysicalRow_valid s j)

#print axioms r7_physical_origin
end
end RectangularH3.SmallWide.Split178
