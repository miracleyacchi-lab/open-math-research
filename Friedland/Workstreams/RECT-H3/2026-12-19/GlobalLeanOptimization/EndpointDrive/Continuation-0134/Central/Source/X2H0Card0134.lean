import X2H0LiteralBanks0134
import Mathlib.Data.Fintype.Prod

namespace RectangularH3.X2

variable {B T W WP Q S U UC : Type*}

def primarySumEquiv0134 :
    PrimaryMark0134 B T W WP ≃ (B ⊕ T) ⊕ ((B × W) ⊕ (T × WP)) where
  toFun
    | .basicOrd b => .inl (.inl b)
    | .specialOrd t => .inl (.inr t)
    | .basicDiff b l => .inr (.inl (b,l))
    | .specialDiff t l => .inr (.inr (t,l))
  invFun
    | .inl (.inl b) => .basicOrd b
    | .inl (.inr t) => .specialOrd t
    | .inr (.inl (b,l)) => .basicDiff b l
    | .inr (.inr (t,l)) => .specialDiff t l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (b|t)|(⟨b,l⟩|⟨t,l⟩) <;> rfl

def secondarySumEquiv0134 :
    SecondaryMark0134 Q S U UC ≃ (Q ⊕ S) ⊕ ((Q × U) ⊕ (S × UC)) where
  toFun
    | .routineOrd q => .inl (.inl q)
    | .specialOrd t => .inl (.inr t)
    | .routineDiff q l => .inr (.inl (q,l))
    | .specialDiff t l => .inr (.inr (t,l))
  invFun
    | .inl (.inl q) => .routineOrd q
    | .inl (.inr t) => .specialOrd t
    | .inr (.inl (q,l)) => .routineDiff q l
    | .inr (.inr (t,l)) => .specialDiff t l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (q|t)|(⟨q,l⟩|⟨t,l⟩) <;> rfl

instance [Fintype B] [Fintype T] [Fintype W] [Fintype WP] :
    Fintype (PrimaryMark0134 B T W WP) :=
  Fintype.ofEquiv _ primarySumEquiv0134.symm

instance [Fintype Q] [Fintype S] [Fintype U] [Fintype UC] :
    Fintype (SecondaryMark0134 Q S U UC) :=
  Fintype.ofEquiv _ secondarySumEquiv0134.symm

theorem primary_card0134 [Fintype B] [Fintype T] [Fintype W] [Fintype WP] :
    Fintype.card (PrimaryMark0134 B T W WP) =
      Fintype.card B+Fintype.card T+Fintype.card B*Fintype.card W+
        Fintype.card T*Fintype.card WP := by
  rw [Fintype.card_congr primarySumEquiv0134]
  simp only [Fintype.card_sum,Fintype.card_prod,add_assoc]

theorem secondary_card0134 [Fintype Q] [Fintype S] [Fintype U] [Fintype UC] :
    Fintype.card (SecondaryMark0134 Q S U UC) =
      Fintype.card Q*(Fintype.card U+1)+
        Fintype.card S*(Fintype.card UC+1) := by
  rw [Fintype.card_congr secondarySumEquiv0134]
  simp only [Fintype.card_sum,Fintype.card_prod]
  ring

/-- The actual (78) list length: ordinary labels are not merged with
derivative labels, and a zero-extra row has zero missing r_i. -/
theorem primary_count_equation78_0134 [Fintype B] [Fintype T] [Fintype W] [Fintype WP]
    (r : ℕ) (he : Fintype.card T≤1) (hr : r≤Fintype.card W)
    (hzero : Fintype.card T=0 → r=0)
    (hwp : Fintype.card WP=Fintype.card W-r) :
    Fintype.card (PrimaryMark0134 B T W WP) =
      (Fintype.card B+Fintype.card T)*(Fintype.card W+1)-r := by
  rw [primary_card0134,hwp]
  rcases (show Fintype.card T=0 ∨ Fintype.card T=1 by omega) with h0|h1
  · have hr0 := hzero h0
    rw [h0,hr0]
    simp [Nat.mul_succ,Nat.add_comm]
  · rw [h1]
    simp only [one_mul,Nat.mul_succ,Nat.add_mul]
    omega

#print axioms primary_card0134
#print axioms secondary_card0134
#print axioms primary_count_equation78_0134

end RectangularH3.X2
