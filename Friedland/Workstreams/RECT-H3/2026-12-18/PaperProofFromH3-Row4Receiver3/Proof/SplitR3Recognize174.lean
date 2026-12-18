import SplitR2UnitOrigin171
import SplitReceiver1Origin167

namespace RectangularH3.SmallWide.Split174
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead1 : CoreBand := ⟨1,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def plain1 : CoreBand := ⟨1,26,13,13,by decide,by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
def earlier1 : TailBand := ⟨1,13,by decide,by decide,by decide⟩

theorem paint0_r3 (l : Fin (m 0)) (hb : (408021897216 : ℕ).testBit l.val=true) :
    paint 0 l=3 := by
  apply Fin.ext
  change (0+2+(if l.val<39 ∧ (408021897216 : ℕ).testBit l.val then 1 else 0)) % 15=3
  rw [if_pos ⟨l.isLt,hb⟩]

theorem paint1_r3 (l : Fin (m 1))
    (hh : ¬(l.val<26 ∧ (49291136 : ℕ).testBit l.val=true)) : paint 1 l=3 := by
  apply Fin.ext
  change (1+2+(if l.val<26 ∧ (49291136 : ℕ).testBit l.val then 1 else 0)) % 15=3
  rw [if_neg hh]

def r3UnitRule (m e : ℕ) : Prop := m=e ∨
  (m<26 ∧ e<26 ∧ m≠e ∧ (if m<e then m else m-1)<13 ∧
    (408021897216 : ℕ).testBit (min m e)=true) ∨
  (26≤m ∧ m<e ∧ e<39 ∧ (408021897216 : ℕ).testBit m=true) ∨
  (39≤m ∧ m<53 ∧ 39≤e ∧ e<53 ∧ m≠e ∧
    (49291136 : ℕ).testBit (min m e-39)=false) ∨
  (53≤m ∧ m<e ∧ e<65 ∧ (49291136 : ℕ).testBit (m-39)=false) ∨
  (65≤m ∧ m<79 ∧ 65≤e ∧ e<79 ∧ m≠e)

instance (m e : ℕ) : Decidable (r3UnitRule m e) := by unfold r3UnitRule; infer_instance

theorem recognize3 {m e : ℕ} (h : r3UnitRule m e) : RecognizedUnit 3 m e := by
  rcases h with h|⟨hm,he,hn,hs,hb⟩|⟨hm,he,he',hb⟩|
    ⟨hm,hm',he,he',hn,hb⟩|⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn⟩
  · exact .ordinary h
  · apply recognize_core 3 Split171.lead0 m e
      (by change 0≤m ∧ m<26; omega) (by change 0≤e ∧ e<26; omega) hn
    · change (if m<e then m-0 else m-0-1)<13
      simpa only [Nat.sub_zero] using hs
    · intro l hl
      change l.val=min m e-0 at hl
      rw [Nat.sub_zero] at hl
      exact paint0_r3 l (hl.symm ▸ hb)
  · apply recognize_tail 3 Split171.earlier0 m e
      (by change 26≤m; omega) he (by change e<39; omega) (by decide)
    intro l hl
    change l.val=m-0 at hl
    rw [Nat.sub_zero] at hl
    exact paint0_r3 l (hl.symm ▸ hb)
  · apply recognize_core 3 lead1 m e
      (by change 39≤m ∧ m<53; omega) (by change 39≤e ∧ e<53; omega) hn
    · change (if m<e then m-39 else m-39-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-39 at hl
      exact paint1_r3 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 3 earlier1 m e
      (by change 53≤m; omega) he (by change e<65; omega) (by decide)
    intro l hl
    change l.val=m-39 at hl
    exact paint1_r3 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_core 3 plain1 m e
      (by change 65≤m ∧ m<79; omega) (by change 65≤e ∧ e<79; omega) hn
    · change (if m<e then m-65 else m-65-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-39 at hl
      exact paint1_r3 l (by omega)

#print axioms recognize3
end
end RectangularH3.SmallWide.Split174
