import SplitR9Recognize180

namespace RectangularH3.SmallWide.Split181
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead8 : CoreBand := ⟨8,0,25,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def earlier8 : TailBand := ⟨8,13,by decide,by decide,by decide⟩

theorem paint7_r10 (l : Fin (m 7)) (hl : l.val<26)
    (hb : (54533888 : ℕ).testBit l.val=true) : paint 7 l=10 := by
  apply Fin.ext
  change (7+2+(if l.val<26 ∧ (54533888 : ℕ).testBit l.val then 1 else 0)) % 15=10
  rw [if_pos ⟨hl,hb⟩]

theorem paint8_r10 (l : Fin (m 8))
    (hh : ¬(l.val<39 ∧ (103079215104 : ℕ).testBit l.val=true)) : paint 8 l=10 := by
  apply Fin.ext
  change (8+2+(if l.val<39 ∧ (103079215104 : ℕ).testBit l.val then 1 else 0)) % 15=10
  rw [if_neg hh]

def r10UnitRule (m e : ℕ) : Prop := m=e ∨
  (276≤m ∧ m<290 ∧ 276≤e ∧ e<290 ∧ m≠e ∧
    (54533888 : ℕ).testBit (min m e-276)=true) ∨
  (290≤m ∧ m<e ∧ e<302 ∧ (54533888 : ℕ).testBit (m-276)=true) ∨
  (316≤m ∧ m<342 ∧ 316≤e ∧ e<342 ∧ m≠e ∧
    (if m<e then m-316 else m-316-1)<13 ∧
    (103079215104 : ℕ).testBit (min m e-316)=false) ∨
  (342≤m ∧ m<e ∧ e<355 ∧ (103079215104 : ℕ).testBit (m-316)=false)

instance (m e : ℕ) : Decidable (r10UnitRule m e) := by unfold r10UnitRule; infer_instance

theorem recognize10 {m e : ℕ} (h : r10UnitRule m e) : RecognizedUnit 10 m e := by
  rcases h with h|⟨hm,hm',he,he',hn,hb⟩|⟨hm,he,he',hb⟩|
    ⟨hm,hm',he,he',hn,hs,hb⟩|⟨hm,he,he',hb⟩
  · exact .ordinary h
  · apply recognize_core 10 Split180.lead7 m e
      (by change 276≤m ∧ m<290; omega) (by change 276≤e ∧ e<290; omega) hn
    · change (if m<e then m-276 else m-276-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-276 at hl
      exact paint7_r10 l (by omega) (hl.symm ▸ hb)
  · apply recognize_tail 10 Split180.earlier7 m e
      (by change 290≤m; omega) he (by change e<302; omega) (by decide)
    intro l hl
    change l.val=m-276 at hl
    exact paint7_r10 l (by omega) (hl.symm ▸ hb)
  · apply recognize_core 10 lead8 m e
      (by change 316≤m ∧ m<342; omega) (by change 316≤e ∧ e<342; omega) hn
    · exact hs
    · intro l hl
      change l.val=min m e-316 at hl
      exact paint8_r10 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 10 earlier8 m e
      (by change 342≤m; omega) he (by change e<355; omega) (by decide)
    intro l hl
    change l.val=m-316 at hl
    exact paint8_r10 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)

#print axioms recognize10
end
end RectangularH3.SmallWide.Split181
