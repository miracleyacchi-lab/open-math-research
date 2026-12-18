import SplitRecognizeAny168
import SplitReceiver1Rules168
import SplitFullChart165

namespace RectangularH3.SmallWide.Split168
open Matrix RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split165
noncomputable section

def lead13 : CoreBand :=
  ⟨13,0,14,14,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def lead14 : CoreBand :=
  ⟨14,0,13,13,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
def plain14 : CoreBand :=
  ⟨14,26,13,13,by decide,by decide,by decide,Or.inr ⟨by decide,by decide⟩⟩
def earlier13 : TailBand := ⟨13,14,by decide,by decide,by decide⟩
def earlier14 : TailBand := ⟨14,13,by decide,by decide,by decide⟩

theorem paint13_r1 (l : Fin (m 13)) (hl : l.val<25)
    (hb : (31465216 : ℕ).testBit l.val=true) : paint 13 l=1 := by
  apply Fin.ext
  change (13+2+(if l.val<25 ∧ (31465216 : ℕ).testBit l.val then 1 else 0)) % 15=1
  rw [if_pos ⟨hl,hb⟩]

theorem paint14_r1 (l : Fin (m 14))
    (hh : ¬(l.val<26 ∧ (57679808 : ℕ).testBit l.val=true)) : paint 14 l=1 := by
  apply Fin.ext
  change (14+2+(if l.val<26 ∧ (57679808 : ℕ).testBit l.val then 1 else 0)) % 15=1
  rw [if_neg hh]

theorem r1_rule_recognized {mid ev : ℕ} (h : r1Rule mid ev) : RecognizedUnit 1 mid ev := by
  rcases h with h|h|h
  · exact .ordinary h
  · rcases h with ⟨hm,hml,he,hel,hne,hb⟩|⟨hm,hm',he,hb⟩
    · apply recognize_core 1 lead13 mid ev
        (by change 513≤mid ∧ mid<528; omega)
        (by change 513≤ev ∧ ev<528; omega) hne
      · change (if mid<ev then mid-513 else mid-513-1)<14
        split <;> omega
      · intro l hl
        change l.val=min mid ev-513 at hl
        exact paint13_r1 l (by omega) (hl.symm ▸ hb)
    · apply recognize_tail 1 earlier13 mid ev
        (by change 528≤mid; omega) hm' (by change ev<538; omega) (by decide)
      intro l hl
      change l.val=mid-513 at hl
      exact paint13_r1 l (by omega) (hl.symm ▸ hb)
  · rcases h with ⟨hm,hml,he,hel,hne,hb⟩|⟨hm,hml,he,hel,hne⟩|⟨hm,hm',he,hb⟩
    · apply recognize_core 1 lead14 mid ev
        (by change 553≤mid ∧ mid<567; omega)
        (by change 553≤ev ∧ ev<567; omega) hne
      · change (if mid<ev then mid-553 else mid-553-1)<13
        split <;> omega
      · intro l hl
        change l.val=min mid ev-553 at hl
        exact paint14_r1 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)
    · apply recognize_core 1 plain14 mid ev
        (by change 579≤mid ∧ mid<593; omega)
        (by change 579≤ev ∧ ev<593; omega) hne
      · change (if mid<ev then mid-579 else mid-579-1)<13
        split <;> omega
      · intro l hl
        change l.val=min mid ev-553 at hl
        exact paint14_r1 l (by omega)
    · apply recognize_tail 1 earlier14 mid ev
        (by change 567≤mid; omega) hm' (by change ev<579; omega) (by decide)
      intro l hl
      change l.val=mid-553 at hl
      exact paint14_r1 l (by intro hh; rw [hl,hb] at hh; exact Bool.noConfusion hh.2)

#print axioms r1_rule_recognized
end
end RectangularH3.SmallWide.Split168
