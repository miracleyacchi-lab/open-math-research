import SplitReceiverJoint174
import SplitR14UnitMiddle185
import SplitR14RankPack185
import SplitReceiver14Third185
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split185
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

abbrev R14Seat := Fin 28 ⊕ Fin 10

def r14SlotInv (g : Fin 38) : Fin 28 ⊕ Fin 10 :=
  let A : Array (Fin 28 ⊕ Fin 10) := #[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inl 8,Sum.inl 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inr 8,Sum.inl 17,Sum.inl 18,Sum.inl 19,Sum.inl 20,Sum.inr 9,Sum.inl 21,Sum.inl 22,Sum.inl 23,Sum.inl 24,Sum.inl 25,Sum.inl 26,Sum.inl 27]
  A[g.val]!

def r14SlotsEquiv : Fin 28 ⊕ Fin 10 ≃ Fin 38 where
  toFun := Sum.elim r14UnitSlots r14NestedSlots
  invFun := r14SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

def r14SeatLabel : R14Seat → Fin 38 := Sum.elim r14UnitSlots r14NestedSlots

def r14AllMiddle (D : R14FrozenReceiverFrame)
    (S : ∀ s,R14FrozenSuccessorFrame s) (E : ∀ s,R14FrozenDonorFrame s)
    (s : R14Seat) : Matrix (Fin 26) (Fin 26) Poly :=
  Sum.elim (unitPoly r14Block D) (fun j => r14NestedLiteral j (S j) D (E j)) s

theorem r14_middle_common (D : R14FrozenReceiverFrame)
    (S : ∀ s,R14FrozenSuccessorFrame s) (E : ∀ s,R14FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r14AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r14AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r14Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r14_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r14NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r14JointLabel (s : R14Seat) (j : Fin 26) : Fin 593 := r14Third (r14SeatLabel s) j

theorem r14_joint_local (D : R14FrozenReceiverFrame)
    (S : ∀ s,R14FrozenSuccessorFrame s) (E : ∀ s,R14FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 14) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 14 T (r14AllMiddle D S E) r14JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r14_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 14 T
  refine ⟨x,q,common_joint_surj 14 T (r14AllMiddle D S E) r14JointLabel r14SlotsEquiv x q hx ?_⟩
  intro s j
  exact r14_third_of_full (commonThirdRaw q) ((commonThirdPoly 14 T).map (eval q)) hfull (r14SeatLabel s) j

#print axioms r14_middle_common
#print axioms r14_joint_local
end
end RectangularH3.SmallWide.Split185
