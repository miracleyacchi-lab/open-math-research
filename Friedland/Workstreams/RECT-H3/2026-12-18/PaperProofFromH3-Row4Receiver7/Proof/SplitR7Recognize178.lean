import SplitR6Recognize177

namespace RectangularH3.SmallWide.Split178
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead5 : CoreBand := ⟨5,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def plain5 : CoreBand := ⟨5,26,13,13,by decide,by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
def earlier5 : TailBand := ⟨5,13,by decide,by decide,by decide⟩

theorem paint4_r7 (l : Fin (m 4)) (hb : (541165879296 : ℕ).testBit l.val=true) : paint 4 l=7 := by
  apply Fin.ext
  change (4+2+(if l.val<39 ∧ (541165879296 : ℕ).testBit l.val then 1 else 0)) % 15=7
  rw [if_pos ⟨l.isLt,hb⟩]

theorem paint5_r7 (l : Fin (m 5))
    (hh : ¬(l.val<26 ∧ (48242432 : ℕ).testBit l.val=true)) : paint 5 l=7 := by
  apply Fin.ext
  change (5+2+(if l.val<26 ∧ (48242432 : ℕ).testBit l.val then 1 else 0)) % 15=7
  rw [if_neg hh]

def r7UnitRule (m e : ℕ) : Prop := m=e ∨
  (184≤m ∧ m<e ∧ e<197 ∧ (541165879296 : ℕ).testBit (m-158)=true) ∨
  (197≤m ∧ m<211 ∧ 197≤e ∧ e<211 ∧ m≠e ∧
    (48242432 : ℕ).testBit (min m e-197)=false) ∨
  (211≤m ∧ m<e ∧ e<223 ∧ (48242432 : ℕ).testBit (m-197)=false) ∨
  (223≤m ∧ m<237 ∧ 223≤e ∧ e<237 ∧ m≠e)

instance (m e : ℕ) : Decidable (r7UnitRule m e) := by unfold r7UnitRule; infer_instance

theorem recognize7 {m e : ℕ} (h : r7UnitRule m e) : RecognizedUnit 7 m e := by
  rcases h with h|⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn,hb⟩|
    ⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn⟩
  · exact .ordinary h
  · apply recognize_tail 7 Split177.earlier4 m e
      (by change 184≤m; omega) he (by change e<197; omega) (by decide)
    intro l hl
    change l.val=m-158 at hl
    exact paint4_r7 l (hl.symm ▸ hb)
  · apply recognize_core 7 lead5 m e
      (by change 197≤m ∧ m<211; omega) (by change 197≤e ∧ e<211; omega) hn
    · change (if m<e then m-197 else m-197-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-197 at hl
      exact paint5_r7 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 7 earlier5 m e
      (by change 211≤m; omega) he (by change e<223; omega) (by decide)
    intro l hl
    change l.val=m-197 at hl
    exact paint5_r7 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_core 7 plain5 m e
      (by change 223≤m ∧ m<237; omega) (by change 223≤e ∧ e<237; omega) hn
    · change (if m<e then m-223 else m-223-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-197 at hl
      exact paint5_r7 l (by omega)

#print axioms recognize7
end
end RectangularH3.SmallWide.Split178
