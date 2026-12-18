import SplitR11PhysicalData182
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split182
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split167 RectangularH3.SmallWide.Split168
noncomputable section

abbrev R11E8 := Fin 26 ⊕ Fin 13 ≃ Fin 39
def R11Free8 (E : R11E8) : Prop := ∀ j : Fin 13, (outPart E j).val=26+j.val

def r11Core8 (E : R11E8) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 26) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 26 (donorFrame E (labels y (lab roster 8)*H) k)) (labels y (lab roster 8))

abbrev R11E9 := Fin 27 ⊕ Fin 13 ≃ Fin 40
def R11Free9 (E : R11E9) : Prop := ∀ j : Fin 13, j.val<12 → (outPart E j).val=14+j.val

def r11Core9 (E : R11E9) (y : ListOf 593 66) (H : Matrix (Fin 66) (Fin 27) ℂ)
    (k : Fin 13) : Coords 66 :=
  vecMul (coreMask 14 (donorFrame E (labels y (lab roster 9)*H) k)) (labels y (lab roster 9))

theorem r11_core_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (E8 : R11E8) (E9 : R11E9) (hE8 : R11Free8 E8) (hE9 : R11Free9 E9)
    (i t k e : ℕ) (h : (R11Desc.combo i t k e).valid) :
    box (axis (11 : Fin 15)) (if i=8 then r11Core8 E8 (midRaw x) (Hc F x 9) ⟨k,h.2.1⟩
       else r11Core9 E9 (midRaw x) (Hc F x 10) ⟨k,h.2.1⟩)
      (z ⟨e,h.2.2.1⟩) ∈ sameRaw roster next address (midRaw x) z := by
  obtain ⟨htk,hk,heBound,h0|h1⟩ := h
  · obtain ⟨rfl,he,hb⟩ := h0
    let u : Fin (tails 8) := ⟨t,by change t<13; omega⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 8 (evalAt 8 (by decide) u) := by
      apply Fin.ext
      change e=316+(26+t)
      omega
    rw [if_pos rfl,he']
    exact fixed_tail_core_origin 8 11 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 9) (hF 9) E8 (fun j _ => hE8 j) u ⟨k,hk⟩ htk
      (paint8_r11 _ hb)
  · obtain ⟨rfl,ht,he,hb⟩ := h1
    let u : Fin (tails 9) := ⟨t,ht⟩
    have he' : (⟨e,heBound⟩ : Fin 593)=lab roster 9 (evalAt 9 (by decide) u) := by
      apply Fin.ext
      change e=355+(14+t)
      omega
    rw [if_neg (by decide : (9 : ℕ)≠8),he']
    exact fixed_tail_core_origin 9 11 (d:=13) (by decide) (by decide)
      (midRaw x) z (Hc F x 10) (hF 10) E9 hE9 u ⟨k,hk⟩ htk
      (paint9_r11 _ (by
        intro hh
        have hh' := hh.2
        change (58727936 : ℕ).testBit (14+t)=true at hh'
        rw [hb] at hh'
        exact Bool.noConfusion hh'))

def r11PhysicalMidAt (E8 : R11E8) (E9 : R11E9) (F : Frames) (x : Params → ℂ) :
    (r : R11Desc) → r.valid → Coords 66
  | .unit m _, h => midRaw x ⟨m,h.1⟩
  | .combo i _ k _, h =>
    if i=8 then r11Core8 E8 (midRaw x) (Hc F x 9) ⟨k,h.2.1⟩
       else r11Core9 E9 (midRaw x) (Hc F x 10) ⟨k,h.2.1⟩

def r11PhysicalMid (E8 : R11E8) (E9 : R11E9) (F : Frames) (x : Params → ℂ)
    (s : Fin 39) (j : Fin 26) : Coords 66 :=
  r11PhysicalMidAt E8 E9 F x (r11PhysicalRow s j) (r11PhysicalRow_valid s j)

theorem r11_descriptor_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E8 : R11E8) (E9 : R11E9) (hE8 : R11Free8 E8) (hE9 : R11Free9 E9)
    (r : R11Desc) (h : r.valid) :
    box (axis (11 : Fin 15)) (r11PhysicalMidAt E8 E9 F x r h)
      (z ⟨r.third,r.third_lt h⟩) ∈ sameRaw roster next address (midRaw x) z := by
  cases r with
  | unit m e => exact recognized_origin 11 F x z hF hP ⟨m,h.1⟩ ⟨e,h.2.1⟩ (recognize11 h.2.2)
  | combo i t k e => exact r11_core_origin F x z hF E8 E9 hE8 hE9 i t k e h

/-- The 1014 listed columns, including the 88 actual masked combinations,
all belong to the same split tangent limit at the given common tuples. -/
theorem r11_physical_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (E8 : R11E8) (E9 : R11E9) (hE8 : R11Free8 E8) (hE9 : R11Free9 E9)
    (s : Fin 39) (j : Fin 26) :
    box (axis (11 : Fin 15)) (r11PhysicalMid E8 E9 F x s j) (z (r11PhysicalThird s j))
      ∈ sameRaw roster next address (midRaw x) z :=
  r11_descriptor_origin F x z hF hP E8 E9 hE8 hE9 _ (r11PhysicalRow_valid s j)

#print axioms r11_physical_origin

end
end RectangularH3.SmallWide.Split182
