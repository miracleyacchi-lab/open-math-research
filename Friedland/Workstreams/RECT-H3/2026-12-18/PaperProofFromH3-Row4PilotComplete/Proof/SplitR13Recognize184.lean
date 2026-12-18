import SplitR12Recognize183

namespace RectangularH3.SmallWide.Split184
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead11 : CoreBand := ⟨11,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def plain11 : CoreBand := ⟨11,26,13,13,by decide,by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
def earlier11 : TailBand := ⟨11,13,by decide,by decide,by decide⟩

theorem paint11_r13 (l : Fin (m 11))
    (hh : ¬(l.val<26 ∧ (41950208 : ℕ).testBit l.val=true)) : paint 11 l=13 := by
  apply Fin.ext
  change (11+2+(if l.val<26 ∧ (41950208 : ℕ).testBit l.val then 1 else 0)) % 15=13
  rw [if_neg hh]

def r13UnitRule (m e : ℕ) : Prop := m=e ∨
  (434≤m ∧ m<448 ∧ 434≤e ∧ e<448 ∧ m≠e ∧
    (41950208 : ℕ).testBit (min m e-434)=false) ∨
  (448≤m ∧ m<e ∧ e<460 ∧ (41950208 : ℕ).testBit (m-434)=false) ∨
  (460≤m ∧ m<474 ∧ 460≤e ∧ e<474 ∧ m≠e)

instance (m e : ℕ) : Decidable (r13UnitRule m e) := by unfold r13UnitRule; infer_instance

theorem recognize13 {m e : ℕ} (h : r13UnitRule m e) : RecognizedUnit 13 m e := by
  rcases h with h|⟨hm,hm',he,he',hn,hb⟩|
    ⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn⟩
  · exact .ordinary h
  · apply recognize_core 13 lead11 m e
      (by change 434≤m ∧ m<448; omega) (by change 434≤e ∧ e<448; omega) hn
    · change (if m<e then m-434 else m-434-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-434 at hl
      exact paint11_r13 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 13 earlier11 m e
      (by change 448≤m; omega) he (by change e<460; omega) (by decide)
    intro l hl
    change l.val=m-434 at hl
    exact paint11_r13 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_core 13 plain11 m e
      (by change 460≤m ∧ m<474; omega) (by change 460≤e ∧ e<474; omega) hn
    · change (if m<e then m-460 else m-460-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-434 at hl
      exact paint11_r13 l (by omega)

#print axioms recognize13
end
end RectangularH3.SmallWide.Split184
