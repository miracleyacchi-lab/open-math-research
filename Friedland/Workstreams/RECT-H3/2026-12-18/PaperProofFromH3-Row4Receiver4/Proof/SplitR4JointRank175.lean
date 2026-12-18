import SplitReceiverJoint174
import SplitR4UnitMiddle175
import SplitR4RankPack175
import SplitReceiver4Third175
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split175
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

abbrev R4Seat := Fin 27 ⊕ Fin 12

def r4SlotInv (g : Fin 39) : Fin 27 ⊕ Fin 12 :=
  let A : Array (Fin 27 ⊕ Fin 12) := #[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inl 8,Sum.inl 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inl 17,Sum.inl 18,Sum.inl 19,Sum.inl 20,Sum.inl 21,Sum.inl 22,Sum.inl 23,Sum.inl 24,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inr 8,Sum.inr 9,Sum.inr 10,Sum.inr 11,Sum.inl 25,Sum.inl 26]
  A[g.val]!

def r4SlotsEquiv : Fin 27 ⊕ Fin 12 ≃ Fin 39 where
  toFun := Sum.elim r4UnitSlots r4NestedSlots
  invFun := r4SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

theorem r4_slots_inl (s : Fin 27) : r4SlotsEquiv (.inl s)=r4UnitSlots s := rfl
theorem r4_slots_inr (s : Fin 12) : r4SlotsEquiv (.inr s)=r4NestedSlots s := rfl

def r4SeatLabel : R4Seat → Fin 39 := Sum.elim r4UnitSlots r4NestedSlots

def r4AllMiddle (D : R4FrozenReceiverFrame)
    (S : ∀ s,R4FrozenSuccessorFrame s) (E : ∀ s,R4FrozenDonorFrame s)
    (s : R4Seat) : Matrix (Fin 27) (Fin 27) Poly :=
  Sum.elim (unitPoly r4Block D) (fun j => r4NestedLiteral j (S j) D (E j)) s

theorem r4_middle_common (D : R4FrozenReceiverFrame)
    (S : ∀ s,R4FrozenSuccessorFrame s) (E : ∀ s,R4FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r4AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r4AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r4Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r4_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r4NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r4JointLabel (s : R4Seat) (j : Fin 27) : Fin 593 := r4Third (r4SeatLabel s) j

theorem r4_joint_local (D : R4FrozenReceiverFrame)
    (S : ∀ s,R4FrozenSuccessorFrame s) (E : ∀ s,R4FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 4) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 4 T (r4AllMiddle D S E) r4JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r4_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 4 T
  refine ⟨x,q,common_joint_surj 4 T (r4AllMiddle D S E) r4JointLabel r4SlotsEquiv x q hx ?_⟩
  intro s j
  exact r4_third_of_full (commonThirdRaw q) ((commonThirdPoly 4 T).map (eval q)) hfull (r4SeatLabel s) j

#print axioms r4_middle_common
#print axioms r4_joint_local
end
end RectangularH3.SmallWide.Split175
