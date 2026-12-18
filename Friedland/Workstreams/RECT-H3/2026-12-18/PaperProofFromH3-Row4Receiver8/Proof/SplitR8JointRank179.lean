import SplitReceiverJoint174
import SplitR8UnitMiddle179
import SplitR8RankPack179
import SplitReceiver8Third179
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split179
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

abbrev R8Seat := Fin 26 ⊕ Fin 13

def r8SlotInv (g : Fin 39) : Fin 26 ⊕ Fin 13 :=
  let A : Array (Fin 26 ⊕ Fin 13) := #[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inl 8,Sum.inl 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inl 17,Sum.inl 18,Sum.inl 19,Sum.inl 20,Sum.inl 21,Sum.inl 22,Sum.inl 23,Sum.inl 24,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inr 8,Sum.inr 9,Sum.inr 10,Sum.inr 11,Sum.inr 12,Sum.inl 25]
  A[g.val]!

def r8SlotsEquiv : Fin 26 ⊕ Fin 13 ≃ Fin 39 where
  toFun := Sum.elim r8UnitSlots r8NestedSlots
  invFun := r8SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

theorem r8_slots_inl (s : Fin 26) : r8SlotsEquiv (.inl s)=r8UnitSlots s := rfl
theorem r8_slots_inr (s : Fin 13) : r8SlotsEquiv (.inr s)=r8NestedSlots s := rfl

def r8SeatLabel : R8Seat → Fin 39 := Sum.elim r8UnitSlots r8NestedSlots

def r8AllMiddle (D : R8FrozenReceiverFrame)
    (S : ∀ s,R8FrozenSuccessorFrame s) (E : ∀ s,R8FrozenDonorFrame s)
    (s : R8Seat) : Matrix (Fin 27) (Fin 27) Poly :=
  Sum.elim (unitPoly r8Block D) (fun j => r8NestedLiteral j (S j) D (E j)) s

theorem r8_middle_common (D : R8FrozenReceiverFrame)
    (S : ∀ s,R8FrozenSuccessorFrame s) (E : ∀ s,R8FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r8AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r8AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r8Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r8_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r8NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r8JointLabel (s : R8Seat) (j : Fin 27) : Fin 593 := r8Third (r8SeatLabel s) j

theorem r8_joint_local (D : R8FrozenReceiverFrame)
    (S : ∀ s,R8FrozenSuccessorFrame s) (E : ∀ s,R8FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 8) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 8 T (r8AllMiddle D S E) r8JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r8_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 8 T
  refine ⟨x,q,common_joint_surj 8 T (r8AllMiddle D S E) r8JointLabel r8SlotsEquiv x q hx ?_⟩
  intro s j
  exact r8_third_of_full (commonThirdRaw q) ((commonThirdPoly 8 T).map (eval q)) hfull (r8SeatLabel s) j

#print axioms r8_middle_common
#print axioms r8_joint_local
end
end RectangularH3.SmallWide.Split179
