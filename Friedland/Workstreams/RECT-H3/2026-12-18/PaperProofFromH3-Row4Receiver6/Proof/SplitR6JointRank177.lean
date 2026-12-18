import SplitReceiverJoint174
import SplitR6UnitMiddle177
import SplitR6RankPack177
import SplitReceiver6Third177
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split177
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

abbrev R6Seat := Fin 28 ⊕ Fin 11

def r6SlotInv (g : Fin 39) : Fin 28 ⊕ Fin 11 :=
  let A : Array (Fin 28 ⊕ Fin 11) := #[Sum.inl 0,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inl 8,Sum.inl 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inl 17,Sum.inl 18,Sum.inl 19,Sum.inl 20,Sum.inl 21,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inr 8,Sum.inr 9,Sum.inr 10,Sum.inl 22,Sum.inl 23,Sum.inl 24,Sum.inl 25,Sum.inl 26,Sum.inl 27]
  A[g.val]!

def r6SlotsEquiv : Fin 28 ⊕ Fin 11 ≃ Fin 39 where
  toFun := Sum.elim r6UnitSlots r6NestedSlots
  invFun := r6SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

theorem r6_slots_inl (s : Fin 28) : r6SlotsEquiv (.inl s)=r6UnitSlots s := rfl
theorem r6_slots_inr (s : Fin 11) : r6SlotsEquiv (.inr s)=r6NestedSlots s := rfl

def r6SeatLabel : R6Seat → Fin 39 := Sum.elim r6UnitSlots r6NestedSlots

def r6AllMiddle (D : R6FrozenReceiverFrame)
    (S : ∀ s,R6FrozenSuccessorFrame s) (E : ∀ s,R6FrozenDonorFrame s)
    (s : R6Seat) : Matrix (Fin 27) (Fin 27) Poly :=
  Sum.elim (unitPoly r6Block D) (fun j => r6NestedLiteral j (S j) D (E j)) s

theorem r6_middle_common (D : R6FrozenReceiverFrame)
    (S : ∀ s,R6FrozenSuccessorFrame s) (E : ∀ s,R6FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r6AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r6AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r6Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r6_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r6NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r6JointLabel (s : R6Seat) (j : Fin 27) : Fin 593 := r6Third (r6SeatLabel s) j

theorem r6_joint_local (D : R6FrozenReceiverFrame)
    (S : ∀ s,R6FrozenSuccessorFrame s) (E : ∀ s,R6FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 6) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 6 T (r6AllMiddle D S E) r6JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r6_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 6 T
  refine ⟨x,q,common_joint_surj 6 T (r6AllMiddle D S E) r6JointLabel r6SlotsEquiv x q hx ?_⟩
  intro s j
  exact r6_third_of_full (commonThirdRaw q) ((commonThirdPoly 6 T).map (eval q)) hfull (r6SeatLabel s) j

#print axioms r6_middle_common
#print axioms r6_joint_local
end
end RectangularH3.SmallWide.Split177
