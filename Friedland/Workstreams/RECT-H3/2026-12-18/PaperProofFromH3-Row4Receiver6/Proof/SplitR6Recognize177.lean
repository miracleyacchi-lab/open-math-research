import SplitR5Recognize176

namespace RectangularH3.SmallWide.Split177
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead4 : CoreBand := ⟨4,0,25,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def earlier4 : TailBand := ⟨4,13,by decide,by decide,by decide⟩

theorem paint3_r6 (l : Fin (m 3)) (hl : l.val<26)
    (hb : (48242560 : ℕ).testBit l.val=true) : paint 3 l=6 := by
  apply Fin.ext
  change (3+2+(if l.val<26 ∧ (48242560 : ℕ).testBit l.val then 1 else 0)) % 15=6
  rw [if_pos ⟨hl,hb⟩]

theorem paint4_r6 (l : Fin (m 4))
    (hh : ¬(l.val<39 ∧ (541165879296 : ℕ).testBit l.val=true)) : paint 4 l=6 := by
  apply Fin.ext
  change (4+2+(if l.val<39 ∧ (541165879296 : ℕ).testBit l.val then 1 else 0)) % 15=6
  rw [if_neg hh]

def r6UnitRule (m e : ℕ) : Prop := m=e ∨
  (118≤m ∧ m<132 ∧ 118≤e ∧ e<132 ∧ m≠e ∧
    (48242560 : ℕ).testBit (min m e-118)=true) ∨
  (132≤m ∧ m<e ∧ e<144 ∧ (48242560 : ℕ).testBit (m-118)=true) ∨
  (158≤m ∧ m<184 ∧ 158≤e ∧ e<184 ∧ m≠e ∧
    (if m<e then m-158 else m-158-1)<13 ∧
    (541165879296 : ℕ).testBit (min m e-158)=false) ∨
  (184≤m ∧ m<e ∧ e<197 ∧ (541165879296 : ℕ).testBit (m-158)=false)

instance (m e : ℕ) : Decidable (r6UnitRule m e) := by unfold r6UnitRule; infer_instance

theorem recognize6 {m e : ℕ} (h : r6UnitRule m e) : RecognizedUnit 6 m e := by
  rcases h with h|⟨hm,hm',he,he',hn,hb⟩|⟨hm,he,he',hb⟩|
    ⟨hm,hm',he,he',hn,hs,hb⟩|⟨hm,he,he',hb⟩
  · exact .ordinary h
  · apply recognize_core 6 Split176.lead3 m e
      (by change 118≤m ∧ m<132; omega) (by change 118≤e ∧ e<132; omega) hn
    · change (if m<e then m-118 else m-118-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-118 at hl
      exact paint3_r6 l (by omega) (hl.symm ▸ hb)
  · apply recognize_tail 6 Split176.earlier3 m e
      (by change 132≤m; omega) he (by change e<144; omega) (by decide)
    intro l hl
    change l.val=m-118 at hl
    exact paint3_r6 l (by omega) (hl.symm ▸ hb)
  · apply recognize_core 6 lead4 m e
      (by change 158≤m ∧ m<184; omega) (by change 158≤e ∧ e<184; omega) hn
    · exact hs
    · intro l hl
      change l.val=min m e-158 at hl
      exact paint4_r6 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 6 earlier4 m e
      (by change 184≤m; omega) he (by change e<197; omega) (by decide)
    intro l hl
    change l.val=m-158 at hl
    exact paint4_r6 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)

#print axioms recognize6
end
end RectangularH3.SmallWide.Split177
