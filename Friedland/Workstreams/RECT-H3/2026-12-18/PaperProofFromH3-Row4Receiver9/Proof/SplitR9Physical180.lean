import SplitR9PhysicalData180
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split180
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R9E6 := Fin 26 ⊕ Fin 13 ≃ Fin 39
abbrev R9E7 := Fin 27 ⊕ Fin 13 ≃ Fin 40

def R9Free6 (E : R9E6) : Prop := ∀ j : Fin 13, (outPart E j).val=26+j.val
def R9Free7 (E : R9E7) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val

def r9Core6 (E : R9E6) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 26 (donorFrame E (labels y (lab roster 6)*H) k)) (labels y (lab roster 6))

def r9Core7 (E : R9E7) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 7)*H) k)) (labels y (lab roster 7))

theorem r9_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E6 : R9E6) (E7 : R9E7) (hE6 : R9Free6 E6) (hE7 : R9Free7 E7)
    (i t k e : ℕ) (h : (R9Desc.combo i t k e).valid) :
    box (axis (9 : Fin 15))
      (if i=6 then r9Core6 E6 (midRaw x) (Hc F x 7) ⟨k,h.2.1⟩
       else r9Core7 E7 (midRaw x) (Hc F x 8) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h0|h1⟩ := h
  · obtain ⟨rfl,he,hb⟩ := h0
    let u : Fin (tails 6) := ⟨t,by change t<13; omega⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 6 (evalAt 6 (by decide) u) := by
      apply Fin.ext
      change e=237+(26+t)
      omega
    rw [if_pos rfl,he']
    exact fixed_tail_core_origin 6 9 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 7) (hF 7) E6 (fun j _ => hE6 j) u ⟨k,hk⟩ htk (paint6_r9 _ hb)
  · obtain ⟨rfl,ht,he,hb⟩ := h1
    let u : Fin (tails 7) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 7 (evalAt 7 (by decide) u) := by
      apply Fin.ext
      change e=276+(14+t)
      omega
    rw [if_neg (by decide : (7 : ℕ)≠6),he']
    exact fixed_tail_core_origin 7 9 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 8) (hF 8) E7 hE7 u ⟨k,hk⟩ htk
      (paint7_r9 _ (by
        intro hh
        have hh' := hh.2
        change (54533888 : ℕ).testBit (14+t)=true at hh'
        rw [hb] at hh'
        exact Bool.noConfusion hh'))

def r9PhysicalMidAt (E6 : R9E6) (E7 : R9E7) (F : Frames) (x : Params → ℂ) :
    (r : R9Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo i _ k _, h =>
    if i=6 then r9Core6 E6 (midRaw x) (Hc F x 7) ⟨k,h.2.1⟩
    else r9Core7 E7 (midRaw x) (Hc F x 8) ⟨k,h.2.1⟩

def r9PhysicalMid (E6 : R9E6) (E7 : R9E7) (F : Frames) (x : Params → ℂ)
    (s : Fin 39) (j : Fin 26) : Coords 66 :=
  r9PhysicalMidAt E6 E7 F x (r9PhysicalRow s j) (r9PhysicalRow_valid s j)

theorem r9_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E6 : R9E6) (E7 : R9E7) (hE6 : R9Free6 E6) (hE7 : R9Free7 E7)
    (r : R9Desc) (h : r.valid) :
    box (axis (9 : Fin 15)) (r9PhysicalMidAt E6 E7 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 9 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize9 h.2.2)
  | combo i t k e => exact r9_core_origin F x z hF E6 E7 hE6 hE7 i t k e h

/-- The 1014 listed columns, including the 94 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r9_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E6 : R9E6) (E7 : R9E7) (hE6 : R9Free6 E6) (hE7 : R9Free7 E7)
    (s : Fin 39) (j : Fin 26) :
    box (axis (9 : Fin 15)) (r9PhysicalMid E6 E7 F x s j) (z (r9PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r9_descriptor_origin F x z hF hP E6 E7 hE6 hE7 _ (r9PhysicalRow_valid s j)

#print axioms r9_physical_origin
end
end RectangularH3.SmallWide.Split180
