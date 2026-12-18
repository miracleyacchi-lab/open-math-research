import SplitR11Recognize182

namespace RectangularH3.SmallWide.Split183
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def lead10 : CoreBand := ⟨10,0,25,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def earlier10 : TailBand := ⟨10,13,by decide,by decide,by decide⟩

theorem paint9_r12 (l : Fin (m 9)) (hl : l.val<26)
    (hb : (58727936 : ℕ).testBit l.val=true) : paint 9 l=12 := by
  apply Fin.ext
  change (9+2+(if l.val<26 ∧ (58727936 : ℕ).testBit l.val then 1 else 0)) % 15=12
  rw [if_pos ⟨hl,hb⟩]

theorem paint10_r12 (l : Fin (m 10))
    : paint 10 l=12 := by
  apply Fin.ext
  change (10+2+(if l.val<39 ∧ (0 : ℕ).testBit l.val then 1 else 0)) % 15=12
  simp

def r12UnitRule (m e : ℕ) : Prop := m=e ∨
  (355≤m ∧ m<369 ∧ 355≤e ∧ e<369 ∧ m≠e ∧
    (58727936 : ℕ).testBit (min m e-355)=true) ∨
  (369≤m ∧ m<e ∧ e<381 ∧ (58727936 : ℕ).testBit (m-355)=true) ∨
  (395≤m ∧ m<421 ∧ 395≤e ∧ e<421 ∧ m≠e ∧
    (if m<e then m-395 else m-395-1)<13 ∧
    (0 : ℕ).testBit (min m e-395)=false) ∨
  (421≤m ∧ m<e ∧ e<434 ∧ (0 : ℕ).testBit (m-395)=false)

instance (m e : ℕ) : Decidable (r12UnitRule m e) := by unfold r12UnitRule; infer_instance

theorem recognize12 {m e : ℕ} (h : r12UnitRule m e) : RecognizedUnit 12 m e := by
  rcases h with h|⟨hm,hm',he,he',hn,hb⟩|⟨hm,he,he',hb⟩|
    ⟨hm,hm',he,he',hn,hs,hb⟩|⟨hm,he,he',hb⟩
  · exact .ordinary h
  · apply recognize_core 12 Split182.lead9 m e
      (by change 355≤m ∧ m<369; omega) (by change 355≤e ∧ e<369; omega) hn
    · change (if m<e then m-355 else m-355-1)<13
      split <;> omega
    · intro l hl
      change l.val=min m e-355 at hl
      exact paint9_r12 l (by omega) (hl.symm ▸ hb)
  · apply recognize_tail 12 Split182.earlier9 m e
      (by change 369≤m; omega) he (by change e<381; omega) (by decide)
    intro l hl
    change l.val=m-355 at hl
    exact paint9_r12 l (by omega) (hl.symm ▸ hb)
  · apply recognize_core 12 lead10 m e
      (by change 395≤m ∧ m<421; omega) (by change 395≤e ∧ e<421; omega) hn
    · exact hs
    · intro l hl
      change l.val=min m e-395 at hl
      exact paint10_r12 l 
  · apply recognize_tail 12 earlier10 m e
      (by change 421≤m; omega) he (by change e<434; omega) (by decide)
    intro l hl
    change l.val=m-395 at hl
    exact paint10_r12 l 

#print axioms recognize12
end
end RectangularH3.SmallWide.Split183
