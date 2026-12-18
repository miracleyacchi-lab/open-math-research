import SplitR3Recognize174

namespace RectangularH3.SmallWide.Split175
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead2 : CoreBand := ⟨2,0,25,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def earlier2 : TailBand := ⟨2,13,by decide,by decide,by decide⟩

theorem paint1_r4 (l : Fin (m 1)) (hl : l.val<26)
    (hb : (49291136 : ℕ).testBit l.val=true) : paint 1 l=4 := by
  apply Fin.ext
  change (1+2+(if l.val<26 ∧ (49291136 : ℕ).testBit l.val then 1 else 0)) % 15=4
  rw [if_pos ⟨hl,hb⟩]

theorem paint2_r4 (l : Fin (m 2))
    (hh : ¬(l.val<39 ∧ (270582939648 : ℕ).testBit l.val=true)) : paint 2 l=4 := by
  apply Fin.ext
  change (2+2+(if l.val<39 ∧ (270582939648 : ℕ).testBit l.val then 1 else 0)) % 15=4
  rw [if_neg hh]

def r4UnitRule (m e : ℕ) : Prop := m=e ∨
  (39≤m ∧ m<53 ∧ 39≤e ∧ e<53 ∧ m≠e ∧
    (49291136 : ℕ).testBit (min m e-39)=true) ∨
  (53≤m ∧ m<e ∧ e<65 ∧ (49291136 : ℕ).testBit (m-39)=true) ∨
  (79≤m ∧ m<105 ∧ 79≤e ∧ e<105 ∧ m≠e ∧
    (if m<e then m-79 else m-79-1)<13 ∧
    (270582939648 : ℕ).testBit (min m e-79)=false) ∨
  (105≤m ∧ m<e ∧ e<118 ∧ (270582939648 : ℕ).testBit (m-79)=false)

instance (m e : ℕ) : Decidable (r4UnitRule m e) := by unfold r4UnitRule; infer_instance

theorem recognize4 {m e : ℕ} (h : r4UnitRule m e) : RecognizedUnit 4 m e := by
  rcases h with h|⟨hm,hm',he,he',hn,hb⟩|⟨hm,he,he',hb⟩|
    ⟨hm,hm',he,he',hn,hs,hb⟩|⟨hm,he,he',hb⟩
  · exact .ordinary h
  · apply recognize_core 4 Split174.lead1 m e
      (by change 39≤m ∧ m<53; omega) (by change 39≤e ∧ e<53; omega) hn
    · change (if m<e then m-39 else m-39-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-39 at hl
      exact paint1_r4 l (by omega) (hl.symm ▸ hb)
  · apply recognize_tail 4 Split174.earlier1 m e
      (by change 53≤m; omega) he (by change e<65; omega) (by decide)
    intro l hl
    change l.val=m-39 at hl
    exact paint1_r4 l (by omega) (hl.symm ▸ hb)
  · apply recognize_core 4 lead2 m e
      (by change 79≤m ∧ m<105; omega) (by change 79≤e ∧ e<105; omega) hn
    · exact hs
    · intro l hl
      change l.val=min m e-79 at hl
      exact paint2_r4 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 4 earlier2 m e
      (by change 105≤m; omega) he (by change e<118; omega) (by decide)
    intro l hl
    change l.val=m-79 at hl
    exact paint2_r4 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)

#print axioms recognize4
end
end RectangularH3.SmallWide.Split175
