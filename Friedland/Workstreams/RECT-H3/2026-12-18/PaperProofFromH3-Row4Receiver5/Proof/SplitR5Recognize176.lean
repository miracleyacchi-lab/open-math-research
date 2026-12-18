import SplitR4Recognize175

namespace RectangularH3.SmallWide.Split176
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead3 : CoreBand := ⟨3,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def plain3 : CoreBand := ⟨3,26,13,13,by decide,by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
def earlier3 : TailBand := ⟨3,13,by decide,by decide,by decide⟩

theorem paint2_r5 (l : Fin (m 2)) (hb : (270582939648 : ℕ).testBit l.val=true) : paint 2 l=5 := by
  apply Fin.ext
  change (2+2+(if l.val<39 ∧ (270582939648 : ℕ).testBit l.val then 1 else 0)) % 15=5
  rw [if_pos ⟨l.isLt,hb⟩]

theorem paint3_r5 (l : Fin (m 3))
    (hh : ¬(l.val<26 ∧ (48242560 : ℕ).testBit l.val=true)) : paint 3 l=5 := by
  apply Fin.ext
  change (3+2+(if l.val<26 ∧ (48242560 : ℕ).testBit l.val then 1 else 0)) % 15=5
  rw [if_neg hh]

def r5UnitRule (m e : ℕ) : Prop := m=e ∨
  (105≤m ∧ m<e ∧ e<118 ∧ (270582939648 : ℕ).testBit (m-79)=true) ∨
  (118≤m ∧ m<132 ∧ 118≤e ∧ e<132 ∧ m≠e ∧
    (48242560 : ℕ).testBit (min m e-118)=false) ∨
  (132≤m ∧ m<e ∧ e<144 ∧ (48242560 : ℕ).testBit (m-118)=false) ∨
  (144≤m ∧ m<158 ∧ 144≤e ∧ e<158 ∧ m≠e)

instance (m e : ℕ) : Decidable (r5UnitRule m e) := by unfold r5UnitRule; infer_instance

theorem recognize5 {m e : ℕ} (h : r5UnitRule m e) : RecognizedUnit 5 m e := by
  rcases h with h|⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn,hb⟩|
    ⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn⟩
  · exact .ordinary h
  · apply recognize_tail 5 Split175.earlier2 m e
      (by change 105≤m; omega) he (by change e<118; omega) (by decide)
    intro l hl
    change l.val=m-79 at hl
    exact paint2_r5 l (hl.symm ▸ hb)
  · apply recognize_core 5 lead3 m e
      (by change 118≤m ∧ m<132; omega) (by change 118≤e ∧ e<132; omega) hn
    · change (if m<e then m-118 else m-118-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-118 at hl
      exact paint3_r5 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 5 earlier3 m e
      (by change 132≤m; omega) he (by change e<144; omega) (by decide)
    intro l hl
    change l.val=m-118 at hl
    exact paint3_r5 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_core 5 plain3 m e
      (by change 144≤m ∧ m<158; omega) (by change 144≤e ∧ e<158; omega) hn
    · change (if m<e then m-144 else m-144-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-118 at hl
      exact paint3_r5 l (by omega)

#print axioms recognize5
end
end RectangularH3.SmallWide.Split176
