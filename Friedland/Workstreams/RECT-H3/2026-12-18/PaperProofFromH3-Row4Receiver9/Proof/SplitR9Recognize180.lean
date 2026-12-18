import SplitR8Recognize179

namespace RectangularH3.SmallWide.Split180
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead7 : CoreBand := ⟨7,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def plain7 : CoreBand := ⟨7,26,13,13,by decide,by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
def earlier7 : TailBand := ⟨7,13,by decide,by decide,by decide⟩

theorem paint6_r9 (l : Fin (m 6)) (hb : (257698037760 : ℕ).testBit l.val=true) : paint 6 l=9 := by
  apply Fin.ext
  change (6+2+(if l.val<39 ∧ (257698037760 : ℕ).testBit l.val then 1 else 0)) % 15=9
  rw [if_pos ⟨l.isLt,hb⟩]

theorem paint7_r9 (l : Fin (m 7))
    (hh : ¬(l.val<26 ∧ (54533888 : ℕ).testBit l.val=true)) : paint 7 l=9 := by
  apply Fin.ext
  change (7+2+(if l.val<26 ∧ (54533888 : ℕ).testBit l.val then 1 else 0)) % 15=9
  rw [if_neg hh]

def r9UnitRule (m e : ℕ) : Prop := m=e ∨
  (263≤m ∧ m<e ∧ e<276 ∧ (257698037760 : ℕ).testBit (m-237)=true) ∨
  (276≤m ∧ m<290 ∧ 276≤e ∧ e<290 ∧ m≠e ∧
    (54533888 : ℕ).testBit (min m e-276)=false) ∨
  (290≤m ∧ m<e ∧ e<302 ∧ (54533888 : ℕ).testBit (m-276)=false) ∨
  (302≤m ∧ m<316 ∧ 302≤e ∧ e<316 ∧ m≠e)

instance (m e : ℕ) : Decidable (r9UnitRule m e) := by unfold r9UnitRule; infer_instance

theorem recognize9 {m e : ℕ} (h : r9UnitRule m e) : RecognizedUnit 9 m e := by
  rcases h with h|⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn,hb⟩|
    ⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn⟩
  · exact .ordinary h
  · apply recognize_tail 9 Split179.earlier6 m e
      (by change 263≤m; omega) he (by change e<276; omega) (by decide)
    intro l hl
    change l.val=m-237 at hl
    exact paint6_r9 l (hl.symm ▸ hb)
  · apply recognize_core 9 lead7 m e
      (by change 276≤m ∧ m<290; omega) (by change 276≤e ∧ e<290; omega) hn
    · change (if m<e then m-276 else m-276-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-276 at hl
      exact paint7_r9 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 9 earlier7 m e
      (by change 290≤m; omega) he (by change e<302; omega) (by decide)
    intro l hl
    change l.val=m-276 at hl
    exact paint7_r9 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_core 9 plain7 m e
      (by change 302≤m ∧ m<316; omega) (by change 302≤e ∧ e<316; omega) hn
    · change (if m<e then m-302 else m-302-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-276 at hl
      exact paint7_r9 l (by omega)

#print axioms recognize9
end
end RectangularH3.SmallWide.Split180
