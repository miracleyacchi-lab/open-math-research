import SplitR12PhysicalData183
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split183
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R12E9 := Fin 27 ⊕ Fin 13 ≃ Fin 40
def R12Free9 (E : R12E9) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val

def r12Core9 (E : R12E9) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 9)*H) k)) (labels y (lab roster 9))

abbrev R12E10 := Fin 26 ⊕ Fin 13 ≃ Fin 39
def R12Free10 (E : R12E10) : Prop := ∀ j : Fin 13, (outPart E j).val=26+j.val

def r12Core10 (E : R12E10) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 26 (donorFrame E (labels y (lab roster 10)*H) k)) (labels y (lab roster 10))

theorem r12_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E9 : R12E9) (E10 : R12E10) (hE9 : R12Free9 E9) (hE10 : R12Free10 E10)
    (i t k e : ℕ) (h : (R12Desc.combo i t k e).valid) :
    box (axis (12 : Fin 15)) (if i=9 then r12Core9 E9 (midRaw x) (Hc F x 10) ⟨k,h.2.1⟩
       else r12Core10 E10 (midRaw x) (Hc F x 11) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h0|h1⟩ := h
  · obtain ⟨rfl,ht,he,hb⟩ := h0
    let u : Fin (tails 9) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 9 (evalAt 9 (by decide) u) := by
      apply Fin.ext
      change e=355+(14+t)
      omega
    rw [if_pos rfl,he']
    exact fixed_tail_core_origin 9 12 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 10) (hF 10) E9 hE9 u ⟨k,hk⟩ htk
      (paint9_r12 _ (show 14+t<26 by omega) hb)
  · obtain ⟨rfl,he⟩ := h1
    let u : Fin (tails 10) := ⟨t,by change t<13; omega⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 10 (evalAt 10 (by decide) u) := by
      apply Fin.ext
      change e=395+(26+t)
      omega
    rw [if_neg (by decide : (10 : ℕ)≠9),he']
    exact fixed_tail_core_origin 10 12 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 11) (hF 11) E10 (fun j _ => hE10 j) u ⟨k,hk⟩ htk
      (paint10_r12 _)

def r12PhysicalMidAt (E9 : R12E9) (E10 : R12E10) (F : Frames) (x : Params → ℂ) :
    (r : R12Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo i _ k _, h =>
    if i=9 then r12Core9 E9 (midRaw x) (Hc F x 10) ⟨k,h.2.1⟩
       else r12Core10 E10 (midRaw x) (Hc F x 11) ⟨k,h.2.1⟩

def r12PhysicalMid (E9 : R12E9) (E10 : R12E10) (F : Frames) (x : Params → ℂ)
    (s : Fin 39) (j : Fin 27) : Coords 66 :=
  r12PhysicalMidAt E9 E10 F x (r12PhysicalRow s j) (r12PhysicalRow_valid s j)

theorem r12_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E9 : R12E9) (E10 : R12E10) (hE9 : R12Free9 E9) (hE10 : R12Free10 E10)
    (r : R12Desc) (h : r.valid) :
    box (axis (12 : Fin 15)) (r12PhysicalMidAt E9 E10 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 12 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize12 h.2.2)
  | combo i t k e => exact r12_core_origin F x z hF E9 E10 hE9 hE10 i t k e h

/-- The 1053 listed columns, including the 100 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r12_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E9 : R12E9) (E10 : R12E10) (hE9 : R12Free9 E9) (hE10 : R12Free10 E10)
    (s : Fin 39) (j : Fin 27) :
    box (axis (12 : Fin 15)) (r12PhysicalMid E9 E10 F x s j) (z (r12PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r12_descriptor_origin F x z hF hP E9 E10 hE9 hE10 _ (r12PhysicalRow_valid s j)

#print axioms r12_physical_origin

end
end RectangularH3.SmallWide.Split183
