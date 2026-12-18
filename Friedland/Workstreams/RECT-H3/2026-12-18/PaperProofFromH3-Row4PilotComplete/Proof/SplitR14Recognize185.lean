import SplitRecognizeAny168

namespace RectangularH3.SmallWide.Split185
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split168
noncomputable section

def lead11 : CoreBand := ⟨11,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def earlier11 : TailBand := ⟨11,13,by decide,by decide,by decide⟩
def lead12 : CoreBand := ⟨12,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def earlier12 : TailBand := ⟨12,13,by decide,by decide,by decide⟩
def plain12 : CoreBand := ⟨12,25,13,13,by decide,by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩

theorem paint11_r14 (l : Fin (m 11)) (hl : l.val<26)
    (hb : (41950208 : ℕ).testBit l.val=true) : paint 11 l=14 := by
  apply Fin.ext
  change (11+2+(if l.val<26 ∧ (41950208 : ℕ).testBit l.val then 1 else 0)) % 15=14
  rw [if_pos ⟨hl,hb⟩]

theorem paint12_r14 (l : Fin (m 12))
    (hh : ¬(l.val<25 ∧ (14688000 : ℕ).testBit l.val=true)) : paint 12 l=14 := by
  apply Fin.ext
  change (12+2+(if l.val<25 ∧ (14688000 : ℕ).testBit l.val then 1 else 0)) % 15=14
  rw [if_neg hh]

def r14UnitRule (m e : ℕ) : Prop := m=e ∨
  (434≤m ∧ m<448 ∧ 434≤e ∧ e<448 ∧ m≠e ∧
    (41950208 : ℕ).testBit (min m e-434)=true) ∨
  (448≤m ∧ m<e ∧ e<460 ∧ (41950208 : ℕ).testBit (m-434)=true) ∨
  (474≤m ∧ m<488 ∧ 474≤e ∧ e<488 ∧ m≠e ∧
    (14688000 : ℕ).testBit (min m e-474)=false) ∨
  (488≤m ∧ m<e ∧ e<499 ∧ (14688000 : ℕ).testBit (m-474)=false) ∨
  (499≤m ∧ m<513 ∧ 499≤e ∧ e<513 ∧ m≠e)

instance (m e : ℕ) : Decidable (r14UnitRule m e) := by unfold r14UnitRule; infer_instance

theorem recognize14 {m e : ℕ} (h : r14UnitRule m e) : RecognizedUnit 14 m e := by
  rcases h with h|⟨hm,hm',he,he',hn,hb⟩|⟨hm,he,he',hb⟩|
    ⟨hm,hm',he,he',hn,hb⟩|⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn⟩
  · exact .ordinary h
  · apply recognize_core 14 lead11 m e
      (by change 434≤m ∧ m<448; omega) (by change 434≤e ∧ e<448; omega) hn
    · change (if m<e then m-434 else m-434-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-434 at hl
      exact paint11_r14 l (by omega) (hl.symm ▸ hb)
  · apply recognize_tail 14 earlier11 m e
      (by change 448≤m; omega) he (by change e<460; omega) (by decide)
    intro l hl
    change l.val=m-434 at hl
    exact paint11_r14 l (by omega) (hl.symm ▸ hb)
  · apply recognize_core 14 lead12 m e
      (by change 474≤m ∧ m<488; omega) (by change 474≤e ∧ e<488; omega) hn
    · change (if m<e then m-474 else m-474-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-474 at hl
      exact paint12_r14 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 14 earlier12 m e
      (by change 488≤m; omega) he (by change e<499; omega) (by decide)
    intro l hl
    change l.val=m-474 at hl
    exact paint12_r14 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_core 14 plain12 m e
      (by change 499≤m ∧ m<513; omega) (by change 499≤e ∧ e<513; omega) hn
    · change (if m<e then m-499 else m-499-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-474 at hl
      exact paint12_r14 l (by omega)

#print axioms recognize14
end
end RectangularH3.SmallWide.Split185
