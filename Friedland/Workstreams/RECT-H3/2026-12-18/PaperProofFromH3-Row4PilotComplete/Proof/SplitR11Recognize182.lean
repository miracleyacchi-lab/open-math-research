import SplitR10Recognize181

namespace RectangularH3.SmallWide.Split182
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead9 : CoreBand := ⟨9,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def plain9 : CoreBand := ⟨9,26,13,13,by decide,by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
def earlier9 : TailBand := ⟨9,13,by decide,by decide,by decide⟩

theorem paint8_r11 (l : Fin (m 8)) (hb : (103079215104 : ℕ).testBit l.val=true) : paint 8 l=11 := by
  apply Fin.ext
  change (8+2+(if l.val<39 ∧ (103079215104 : ℕ).testBit l.val then 1 else 0)) % 15=11
  rw [if_pos ⟨l.isLt,hb⟩]

theorem paint9_r11 (l : Fin (m 9))
    (hh : ¬(l.val<26 ∧ (58727936 : ℕ).testBit l.val=true)) : paint 9 l=11 := by
  apply Fin.ext
  change (9+2+(if l.val<26 ∧ (58727936 : ℕ).testBit l.val then 1 else 0)) % 15=11
  rw [if_neg hh]

def r11UnitRule (m e : ℕ) : Prop := m=e ∨
  (342≤m ∧ m<e ∧ e<355 ∧ (103079215104 : ℕ).testBit (m-316)=true) ∨
  (355≤m ∧ m<369 ∧ 355≤e ∧ e<369 ∧ m≠e ∧
    (58727936 : ℕ).testBit (min m e-355)=false) ∨
  (369≤m ∧ m<e ∧ e<381 ∧ (58727936 : ℕ).testBit (m-355)=false) ∨
  (381≤m ∧ m<395 ∧ 381≤e ∧ e<395 ∧ m≠e)

instance (m e : ℕ) : Decidable (r11UnitRule m e) := by unfold r11UnitRule; infer_instance

theorem recognize11 {m e : ℕ} (h : r11UnitRule m e) : RecognizedUnit 11 m e := by
  rcases h with h|⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn,hb⟩|
    ⟨hm,he,he',hb⟩|⟨hm,hm',he,he',hn⟩
  · exact .ordinary h
  · apply recognize_tail 11 Split181.earlier8 m e
      (by change 342≤m; omega) he (by change e<355; omega) (by decide)
    intro l hl
    change l.val=m-316 at hl
    exact paint8_r11 l (hl.symm ▸ hb)
  · apply recognize_core 11 lead9 m e
      (by change 355≤m ∧ m<369; omega) (by change 355≤e ∧ e<369; omega) hn
    · change (if m<e then m-355 else m-355-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-355 at hl
      exact paint9_r11 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_tail 11 earlier9 m e
      (by change 369≤m; omega) he (by change e<381; omega) (by decide)
    intro l hl
    change l.val=m-355 at hl
    exact paint9_r11 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
  · apply recognize_core 11 plain9 m e
      (by change 381≤m ∧ m<395; omega) (by change 381≤e ∧ e<395; omega) hn
    · change (if m<e then m-381 else m-381-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-355 at hl
      exact paint9_r11 l (by omega)

#print axioms recognize11
end
end RectangularH3.SmallWide.Split182
