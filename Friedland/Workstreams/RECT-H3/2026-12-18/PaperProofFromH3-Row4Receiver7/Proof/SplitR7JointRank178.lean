import SplitReceiverJoint174
import SplitR7UnitMiddle178
import SplitR7RankPack178
import SplitReceiver7Third178
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split178
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

abbrev R7Seat := Fin 25 ⊕ Fin 14

def r7SlotInv (g : Fin 39) : Fin 25 ⊕ Fin 14 :=
  let A : Array (Fin 25 ⊕ Fin 14) := #[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inl 8,Sum.inl 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inl 17,Sum.inr 8,Sum.inr 9,Sum.inr 10,Sum.inr 11,Sum.inr 12,Sum.inr 13,Sum.inl 18,Sum.inl 19,Sum.inl 20,Sum.inl 21,Sum.inl 22,Sum.inl 23,Sum.inl 24]
  A[g.val]!

def r7SlotsEquiv : Fin 25 ⊕ Fin 14 ≃ Fin 39 where
  toFun := Sum.elim r7UnitSlots r7NestedSlots
  invFun := r7SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

theorem r7_slots_inl (s : Fin 25) : r7SlotsEquiv (.inl s)=r7UnitSlots s := rfl
theorem r7_slots_inr (s : Fin 14) : r7SlotsEquiv (.inr s)=r7NestedSlots s := rfl

def r7SeatLabel : R7Seat → Fin 39 := Sum.elim r7UnitSlots r7NestedSlots

def r7AllMiddle (D : R7FrozenReceiverFrame)
    (S : ∀ s,R7FrozenSuccessorFrame s) (E : ∀ s,R7FrozenDonorFrame s)
    (s : R7Seat) : Matrix (Fin 26) (Fin 26) Poly :=
  Sum.elim (unitPoly r7Block D) (fun j => r7NestedLiteral j (S j) D (E j)) s

theorem r7_middle_common (D : R7FrozenReceiverFrame)
    (S : ∀ s,R7FrozenSuccessorFrame s) (E : ∀ s,R7FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r7AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r7AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r7Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r7_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r7NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r7JointLabel (s : R7Seat) (j : Fin 26) : Fin 593 := r7Third (r7SeatLabel s) j

theorem r7_joint_local (D : R7FrozenReceiverFrame)
    (S : ∀ s,R7FrozenSuccessorFrame s) (E : ∀ s,R7FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 7) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 7 T (r7AllMiddle D S E) r7JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r7_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 7 T
  refine ⟨x,q,common_joint_surj 7 T (r7AllMiddle D S E) r7JointLabel r7SlotsEquiv x q hx ?_⟩
  intro s j
  exact r7_third_of_full (commonThirdRaw q) ((commonThirdPoly 7 T).map (eval q)) hfull (r7SeatLabel s) j

#print axioms r7_middle_common
#print axioms r7_joint_local
end
end RectangularH3.SmallWide.Split178
