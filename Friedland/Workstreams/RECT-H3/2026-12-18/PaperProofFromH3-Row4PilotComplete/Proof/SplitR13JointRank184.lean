import SplitReceiverJoint174
import SplitR13UnitMiddle184
import SplitR13RankPack184
import SplitReceiver13Third184
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split184
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

abbrev R13Seat := Fin 29 ⊕ Fin 10

def r13SlotInv (g : Fin 39) : Fin 29 ⊕ Fin 10 :=
  let A : Array (Fin 29 ⊕ Fin 10) := #[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inl 8,Sum.inl 9,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inr 8,Sum.inr 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inl 17,Sum.inl 18,Sum.inl 19,Sum.inl 20,Sum.inl 21,Sum.inl 22,Sum.inl 23,Sum.inl 24,Sum.inl 25,Sum.inl 26,Sum.inl 27,Sum.inl 28]
  A[g.val]!

def r13SlotsEquiv : Fin 29 ⊕ Fin 10 ≃ Fin 39 where
  toFun := Sum.elim r13UnitSlots r13NestedSlots
  invFun := r13SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

def r13SeatLabel : R13Seat → Fin 39 := Sum.elim r13UnitSlots r13NestedSlots

def r13AllMiddle (D : R13FrozenReceiverFrame)
    (S : ∀ s,R13FrozenSuccessorFrame s) (E : ∀ s,R13FrozenDonorFrame s)
    (s : R13Seat) : Matrix (Fin 26) (Fin 26) Poly :=
  Sum.elim (unitPoly r13Block D) (fun j => r13NestedLiteral j (S j) D (E j)) s

theorem r13_middle_common (D : R13FrozenReceiverFrame)
    (S : ∀ s,R13FrozenSuccessorFrame s) (E : ∀ s,R13FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r13AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r13AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r13Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r13_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r13NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r13JointLabel (s : R13Seat) (j : Fin 26) : Fin 593 := r13Third (r13SeatLabel s) j

theorem r13_joint_local (D : R13FrozenReceiverFrame)
    (S : ∀ s,R13FrozenSuccessorFrame s) (E : ∀ s,R13FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 13) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 13 T (r13AllMiddle D S E) r13JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r13_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 13 T
  refine ⟨x,q,common_joint_surj 13 T (r13AllMiddle D S E) r13JointLabel r13SlotsEquiv x q hx ?_⟩
  intro s j
  exact r13_third_of_full (commonThirdRaw q) ((commonThirdPoly 13 T).map (eval q)) hfull (r13SeatLabel s) j

#print axioms r13_middle_common
#print axioms r13_joint_local
end
end RectangularH3.SmallWide.Split184
