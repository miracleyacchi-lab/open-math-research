import SplitR7Recognize178

namespace RectangularH3.SmallWide.Split179
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead6 : CoreBand := ⟨6,0,25,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def earlier6 : TailBand := ⟨6,13,by decide,by decide,by decide⟩

theorem paint5_r8 (l : Fin (m 5)) (hl : l.val<26)
    (hb : (48242432 : ℕ).testBit l.val=true) : paint 5 l=8 := by
  apply Fin.ext
  change (5+2+(if l.val<26 ∧ (48242432 : ℕ).testBit l.val then 1 else 0)) % 15=8
  rw [if_pos ⟨hl,hb⟩]

theorem paint6_r8 (l : Fin (m 6))
    (hh : ¬(l.val<39 ∧ (257698037760 : ℕ).testBit l.val=true)) : paint 6 l=8 := by
  apply Fin.ext
  change (6+2+(if l.val<39 ∧ (257698037760 : ℕ).testBit l.val then 1 else 0)) % 15=8
  rw [if_neg hh]

def r8UnitRule (m e : ℕ) : Prop := m=e ∨
  (197≤m ∧ m<211 ∧ 197≤e ∧ e<211 ∧ m≠e ∧
    (48242432 : ℕ).testBit (min m e-197)=true) ∨
  (211≤m ∧ m<e ∧ e<223 ∧ (48242432 : ℕ).testBit (m-197)=true) ∨
  (237≤m ∧ m<263 ∧ 237≤e ∧ e<263 ∧ m≠e ∧
    (if m<e then m-237 else m-237-1)<13 ∧
    (257698037760 : ℕ).testBit (min m e-237)=false) ∨
  (263≤m ∧ m<e ∧ e<276 ∧ (257698037760 : ℕ).testBit (m-237)=false)

instance (m e : ℕ) : Decidable (r8UnitRule m e) := by unfold r8UnitRule; infer_instance

theorem recognize8 {m e : ℕ} (h : r8UnitRule m e) : RecognizedUnit 8 m e := by
  rcases h with h|⟨hm,hm',he,he',hn,hb⟩|⟨hm,he,he',hb⟩|
    ⟨hm,hm',he,he',hn,hs,hb⟩|⟨hm,he,he',hb⟩
  · exact .ordinary h
  · apply recognize_core 8 Split178.lead5 m e
      (by change 197≤m ∧ m<211; omega) (by change 197≤e ∧ e<211; omega) hn
    · change (if m<e then m-197 else m-197-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-197 at hl
      exact paint5_r8 l (by omega) (hl.symm ▸ hb)
  · apply recognize_tail 8 Split178.earlier5 m e
      (by change 211≤m; omega) he (by change e<223; omega) (by decide)
    intro l hl
    change l.val=m-197 at hl
    exact paint5_r8 l (by omega) (hl.symm ▸ hb)
  · apply recognize_core 8 lead6 m e
      (by change 237≤m ∧ m<263; omega) (by change 237≤e ∧ e<263; omega) hn
    · exact hs
    · intro l hl
      change l.val=min m e-237 at hl
      exact paint6_r8 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 8 earlier6 m e
      (by change 263≤m; omega) he (by change e<276; omega) (by decide)
    intro l hl
    change l.val=m-237 at hl
    exact paint6_r8 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)

#print axioms recognize8
end
end RectangularH3.SmallWide.Split179
