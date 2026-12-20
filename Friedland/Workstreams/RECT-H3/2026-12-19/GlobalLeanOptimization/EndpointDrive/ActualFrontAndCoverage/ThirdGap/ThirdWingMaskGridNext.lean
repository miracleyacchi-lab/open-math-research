import WingAOP125110
import SplitGridBatch27
import ThirdNegativeArithmeticModel
import Init.Data.Nat.Bitwise.Lemmas

namespace RectangularH3.EarlyTransport46
open ThirdNegativeArithmetic SplitBatch27

def thirdWingMaskRowSoundNext (a : ℕ) : Prop :=
  (wingMasks[a]!) < 2^65 ∧
  ∀ b : Fin 65, (wingMasks[a]!).testBit b=true →
    13≤a ∧ a≤24 ∧ a≤b.val ∧
      a+32*b.val+4096*(a+b.val+1) ∈ wingAOPKeys110

instance thirdWingMaskRowSoundDecidableNext (a : ℕ) :
    Decidable (thirdWingMaskRowSoundNext a) := by
  unfold thirdWingMaskRowSoundNext
  infer_instance

theorem thirdWingMaskRowGrid_next {a b : ℕ} (hs : thirdWingMaskRowSoundNext a)
    (hm : (wingMasks[a]!).testBit b=true) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  have hb : b<65 := by
    by_contra! ht
    have hm' : (wingMasks[a]!).testBit b=false :=
      Nat.testBit_lt_two_pow (hs.1.trans_le (Nat.pow_le_pow_right (by decide : 0<2) ht))
    simp [hm'] at hm
  obtain ⟨ha,ha',hab,hkey⟩ := hs.2 ⟨b,hb⟩ hm
  exact wingAOPArchive110.key (by omega) (by omega) hkey

#print axioms thirdWingMaskRowGrid_next
end RectangularH3.EarlyTransport46
