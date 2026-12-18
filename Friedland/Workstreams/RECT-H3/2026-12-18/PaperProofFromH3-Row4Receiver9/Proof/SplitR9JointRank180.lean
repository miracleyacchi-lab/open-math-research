import SplitReceiverJoint174
import SplitR9UnitMiddle180
import SplitR9RankPack180
import SplitReceiver9Third180
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split180
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

abbrev R9Seat := Fin 26 ⊕ Fin 13

def r9SlotInv (g : Fin 39) : Fin 26 ⊕ Fin 13 :=
  let A : Array (Fin 26 ⊕ Fin 13) := #[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inr 8,Sum.inl 8,Sum.inl 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inr 9,Sum.inr 10,Sum.inr 11,Sum.inr 12,Sum.inl 17,Sum.inl 18,Sum.inl 19,Sum.inl 20,Sum.inl 21,Sum.inl 22,Sum.inl 23,Sum.inl 24,Sum.inl 25]
  A[g.val]!

def r9SlotsEquiv : Fin 26 ⊕ Fin 13 ≃ Fin 39 where
  toFun := Sum.elim r9UnitSlots r9NestedSlots
  invFun := r9SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

theorem r9_slots_inl (s : Fin 26) : r9SlotsEquiv (.inl s)=r9UnitSlots s := rfl
theorem r9_slots_inr (s : Fin 13) : r9SlotsEquiv (.inr s)=r9NestedSlots s := rfl

def r9SeatLabel : R9Seat → Fin 39 := Sum.elim r9UnitSlots r9NestedSlots

def r9AllMiddle (D : R9FrozenReceiverFrame)
    (S : ∀ s,R9FrozenSuccessorFrame s) (E : ∀ s,R9FrozenDonorFrame s)
    (s : R9Seat) : Matrix (Fin 26) (Fin 26) Poly :=
  Sum.elim (unitPoly r9Block D) (fun j => r9NestedLiteral j (S j) D (E j)) s

theorem r9_middle_common (D : R9FrozenReceiverFrame)
    (S : ∀ s,R9FrozenSuccessorFrame s) (E : ∀ s,R9FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r9AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r9AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r9Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r9_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r9NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r9JointLabel (s : R9Seat) (j : Fin 26) : Fin 593 := r9Third (r9SeatLabel s) j

theorem r9_joint_local (D : R9FrozenReceiverFrame)
    (S : ∀ s,R9FrozenSuccessorFrame s) (E : ∀ s,R9FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 9) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 9 T (r9AllMiddle D S E) r9JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r9_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 9 T
  refine ⟨x,q,common_joint_surj 9 T (r9AllMiddle D S E) r9JointLabel r9SlotsEquiv x q hx ?_⟩
  intro s j
  exact r9_third_of_full (commonThirdRaw q) ((commonThirdPoly 9 T).map (eval q)) hfull (r9SeatLabel s) j

#print axioms r9_middle_common
#print axioms r9_joint_local
end
end RectangularH3.SmallWide.Split180
