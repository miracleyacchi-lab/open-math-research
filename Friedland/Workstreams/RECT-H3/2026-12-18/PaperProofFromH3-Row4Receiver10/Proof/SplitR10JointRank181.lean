import SplitReceiverJoint174
import SplitR10UnitMiddle181
import SplitR10RankPack181
import SplitReceiver10Third181
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split181
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

abbrev R10Seat := Fin 25 ⊕ Fin 14

def r10SlotInv (g : Fin 39) : Fin 25 ⊕ Fin 14 :=
  let A : Array (Fin 25 ⊕ Fin 14) := #[Sum.inl 0,Sum.inl 1,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inl 8,Sum.inl 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inl 17,Sum.inl 18,Sum.inl 19,Sum.inl 20,Sum.inl 21,Sum.inl 22,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inr 8,Sum.inr 9,Sum.inr 10,Sum.inr 11,Sum.inr 12,Sum.inr 13,Sum.inl 23,Sum.inl 24]
  A[g.val]!

def r10SlotsEquiv : Fin 25 ⊕ Fin 14 ≃ Fin 39 where
  toFun := Sum.elim r10UnitSlots r10NestedSlots
  invFun := r10SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

def r10SeatLabel : R10Seat → Fin 39 := Sum.elim r10UnitSlots r10NestedSlots

def r10AllMiddle (D : R10FrozenReceiverFrame)
    (S : ∀ s,R10FrozenSuccessorFrame s) (E : ∀ s,R10FrozenDonorFrame s)
    (s : R10Seat) : Matrix (Fin 27) (Fin 27) Poly :=
  Sum.elim (unitPoly r10Block D) (fun j => r10NestedLiteral j (S j) D (E j)) s

theorem r10_middle_common (D : R10FrozenReceiverFrame)
    (S : ∀ s,R10FrozenSuccessorFrame s) (E : ∀ s,R10FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r10AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r10AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r10Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r10_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r10NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r10JointLabel (s : R10Seat) (j : Fin 27) : Fin 593 := r10Third (r10SeatLabel s) j

theorem r10_joint_local (D : R10FrozenReceiverFrame)
    (S : ∀ s,R10FrozenSuccessorFrame s) (E : ∀ s,R10FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 10) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 10 T (r10AllMiddle D S E) r10JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r10_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 10 T
  refine ⟨x,q,common_joint_surj 10 T (r10AllMiddle D S E) r10JointLabel r10SlotsEquiv x q hx ?_⟩
  intro s j
  exact r10_third_of_full (commonThirdRaw q) ((commonThirdPoly 10 T).map (eval q)) hfull (r10SeatLabel s) j

#print axioms r10_middle_common
#print axioms r10_joint_local
end
end RectangularH3.SmallWide.Split181
