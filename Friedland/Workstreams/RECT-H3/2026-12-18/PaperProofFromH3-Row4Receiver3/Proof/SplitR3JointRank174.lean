import SplitReceiverJoint174
import SplitR3UnitMiddle174
import SplitR3RankPack174
import SplitReceiver3Third174
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split174
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
noncomputable section

abbrev R3Seat := Fin 26 ⊕ Fin 13

def r3SlotInv (g : Fin 39) : Fin 26 ⊕ Fin 13 :=
  let A : Array (Fin 26 ⊕ Fin 13) := #[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inl 7,Sum.inl 8,Sum.inl 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inl 17,Sum.inl 18,Sum.inr 7,Sum.inr 8,Sum.inr 9,Sum.inr 10,Sum.inr 11,Sum.inr 12,Sum.inl 19,Sum.inl 20,Sum.inl 21,Sum.inl 22,Sum.inl 23,Sum.inl 24,Sum.inl 25]
  A[g.val]!

def r3SlotsEquiv : Fin 26 ⊕ Fin 13 ≃ Fin 39 where
  toFun := Sum.elim r3UnitSlots r3NestedSlots
  invFun := r3SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

theorem r3_slots_inl (s : Fin 26) : r3SlotsEquiv (.inl s)=r3UnitSlots s := rfl
theorem r3_slots_inr (s : Fin 13) : r3SlotsEquiv (.inr s)=r3NestedSlots s := rfl

def r3SeatLabel : R3Seat → Fin 39 := Sum.elim r3UnitSlots r3NestedSlots

def r3AllMiddle (D : R3FrozenReceiverFrame)
    (S : ∀ s,R3FrozenSuccessorFrame s) (E : ∀ s,R3FrozenDonorFrame s)
    (s : R3Seat) : Matrix (Fin 26) (Fin 26) Poly :=
  Sum.elim (unitPoly r3Block D) (fun j => r3NestedLiteral j (S j) D (E j)) s

theorem r3_middle_common (D : R3FrozenReceiverFrame)
    (S : ∀ s,R3FrozenSuccessorFrame s) (E : ∀ s,R3FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r3AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r3AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r3Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r3_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r3NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r3JointLabel (s : R3Seat) (j : Fin 26) : Fin 593 := r3Third (r3SeatLabel s) j

theorem r3_joint_local (D : R3FrozenReceiverFrame)
    (S : ∀ s,R3FrozenSuccessorFrame s) (E : ∀ s,R3FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 3) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 3 T (r3AllMiddle D S E) r3JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r3_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 3 T
  refine ⟨x,q,common_joint_surj 3 T (r3AllMiddle D S E) r3JointLabel r3SlotsEquiv x q hx ?_⟩
  intro s j
  exact r3_third_of_full (commonThirdRaw q) ((commonThirdPoly 3 T).map (eval q)) hfull (r3SeatLabel s) j

#print axioms r3_middle_common
#print axioms r3_joint_local
end
end RectangularH3.SmallWide.Split174
