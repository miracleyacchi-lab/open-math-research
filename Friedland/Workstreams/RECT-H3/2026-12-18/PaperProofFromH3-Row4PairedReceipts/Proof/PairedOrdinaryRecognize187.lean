import PairedOrdinaryUnit0186
import PairedUnitRecognition186

namespace RectangularH3.SmallWide.Paired186.Ordinary
open RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
noncomputable section

abbrev leading13 : CoreBand 71 mass next coreWidth tailWidth :=
  ⟨13,0,27,15,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
abbrev earlier13 : TailBand 71 mass next coreWidth tailWidth :=
  ⟨13,15,by decide,by decide,by decide⟩
abbrev earlier14 : TailBand 71 mass next coreWidth tailWidth :=
  ⟨14,16,by decide,by decide,by decide⟩

theorem labelVal (i : Fin 16) (j : Fin (mass i)) :
    (lab roster i j).val=start i+j.val := rfl

def rule0 (m e : ℕ) : Prop := m=e ∨
  (559≤m ∧ m<587 ∧ 559≤e ∧ e<587 ∧ m≠e ∧
    (if m<e then m-559 else m-559-1)<15 ∧
    (4191888097280 : ℕ).testBit (min m e-559)=true) ∨
  (587≤m ∧ m<e ∧ e<602 ∧ (4191888097280 : ℕ).testBit (m-559)=true) ∨
  (602≤m ∧ m<629 ∧ 602≤e ∧ e<629 ∧ m≠e ∧
    (if m<e then m-602 else m-602-1)<16 ∧
    (8778913193984 : ℕ).testBit (min m e-602)=false) ∨
  (629≤m ∧ m<e ∧ e<645 ∧ (8778913193984 : ℕ).testBit (m-602)=false)

instance (m e : ℕ) : Decidable (rule0 m e) := by unfold rule0; infer_instance

theorem ink13_zero (l : Fin (mass 13)) (h : (4191888097280 : ℕ).testBit l.val=true) :
    ink 13 l=0 := by
  apply Fin.ext
  change (13+2+(if l.val<43 ∧ (4191888097280 : ℕ).testBit l.val=true then 1 else 0))%16=0
  rw [if_pos ⟨l.isLt,h⟩]

theorem ink14_zero (l : Fin (mass 14)) (h : (8778913193984 : ℕ).testBit l.val=false) :
    ink 14 l=0 := by
  apply Fin.ext
  change (14+2+(if l.val<43 ∧ (8778913193984 : ℕ).testBit l.val=true then 1 else 0))%16=0
  rw [if_neg (by rw [h]; simp)]

theorem recognize0 {m e : Fin 689} (h : rule0 m.val e.val) :
    UnitOrigin (b:=71) (next:=next) (W:=coreWidth) (T:=tailWidth) roster ink 0 m e := by
  rcases h with h|⟨hm,hm',he,he',hne,hp,hb⟩|⟨hm,he,he',hb⟩|
    ⟨hm,hm',he,he',hne,hp,hb⟩|⟨hm,he,he',hb⟩
  · have hm : m=e := Fin.ext h
    rw [hm]
    exact .ordinary 0 e
  · apply unit_recognize_core roster ink start labelVal 0 leading13 m e
      (by exact ⟨hm,hm'⟩) (by exact ⟨he,he'⟩) hne hp
    intro l hl
    apply ink13_zero
    exact hl.symm ▸ hb
  · apply unit_recognize_tail roster ink start labelVal 0 earlier13 m e hm he he' (by decide)
    intro l hl
    apply ink13_zero
    exact hl.symm ▸ hb
  · apply unit_recognize_core roster ink start labelVal 0 leading14 m e
      (by exact ⟨hm,hm'⟩) (by exact ⟨he,he'⟩) hne hp
    intro l hl
    apply ink14_zero
    exact hl.symm ▸ hb
  · apply unit_recognize_tail roster ink start labelVal 0 earlier14 m e hm he he' (by decide)
    intro l hl
    apply ink14_zero
    exact hl.symm ▸ hb

#print axioms recognize0
end
end RectangularH3.SmallWide.Paired186.Ordinary
