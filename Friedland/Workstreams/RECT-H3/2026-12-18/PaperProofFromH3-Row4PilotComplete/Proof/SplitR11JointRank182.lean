import SplitReceiverJoint174
import SplitR11UnitMiddle182
import SplitR11RankPack182
import SplitReceiver11Third182
import SixOneCommonSurj140

namespace RectangularH3.SmallWide.Split182
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
open RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split174
noncomputable section

abbrev R11Seat := Fin 28 ⊕ Fin 11

def r11SlotInv (g : Fin 39) : Fin 28 ⊕ Fin 11 :=
  let A : Array (Fin 28 ⊕ Fin 11) := #[Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,Sum.inl 8,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 5,Sum.inr 6,Sum.inr 7,Sum.inr 8,Sum.inl 9,Sum.inl 10,Sum.inl 11,Sum.inl 12,Sum.inl 13,Sum.inl 14,Sum.inl 15,Sum.inl 16,Sum.inr 9,Sum.inr 10,Sum.inl 17,Sum.inl 18,Sum.inl 19,Sum.inl 20,Sum.inl 21,Sum.inl 22,Sum.inl 23,Sum.inl 24,Sum.inl 25,Sum.inl 26,Sum.inl 27]
  A[g.val]!

def r11SlotsEquiv : Fin 28 ⊕ Fin 11 ≃ Fin 39 where
  toFun := Sum.elim r11UnitSlots r11NestedSlots
  invFun := r11SlotInv
  left_inv := by
    intro s
    rcases s with s|s <;> fin_cases s <;> decide +kernel
  right_inv := by
    intro g
    fin_cases g <;> decide +kernel

def r11SeatLabel : R11Seat → Fin 39 := Sum.elim r11UnitSlots r11NestedSlots

def r11AllMiddle (D : R11FrozenReceiverFrame)
    (S : ∀ s,R11FrozenSuccessorFrame s) (E : ∀ s,R11FrozenDonorFrame s)
    (s : R11Seat) : Matrix (Fin 26) (Fin 26) Poly :=
  Sum.elim (unitPoly r11Block D) (fun j => r11NestedLiteral j (S j) D (E j)) s

theorem r11_middle_common (D : R11FrozenReceiverFrame)
    (S : ∀ s,R11FrozenSuccessorFrame s) (E : ∀ s,R11FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v)
    (den : Poly) (hd : den≠0) :
    ∃ x : Params → ℂ, eval x den≠0 ∧
      ∀ s, Function.Surjective (((r11AllMiddle D S E s).map (eval x)).mulVec) := by
  refine normalized_common_receiver_open (r11AllMiddle D S E) ?_ hd
  intro s
  cases s with
  | inl s => exact unitPoly_local r11Block D s
  | inr s =>
    obtain ⟨p,hp⟩ := r11_nested_literal_local s (S s) D (E s) (hS s)
    change ∃ x, Function.Surjective (((r11NestedLiteral s (S s) D (E s)).map (eval x)).mulVec)
    refine ⟨p,?_⟩
    rw [hp]
    exact fun u => ⟨u,Matrix.one_mulVec u⟩

def r11JointLabel (s : R11Seat) (j : Fin 26) : Fin 593 := r11Third (r11SeatLabel s) j

theorem r11_joint_local (D : R11FrozenReceiverFrame)
    (S : ∀ s,R11FrozenSuccessorFrame s) (E : ∀ s,R11FrozenDonorFrame s)
    (hS : ∀ s u v,outPart (S s) u≠outPart D v) (T : ThirdFrame 11) :
    ∃ x : Params → ℂ, ∃ q : ThirdParams → ℂ, Function.Surjective
      (((commonJointMatrix 11 T (r11AllMiddle D S E) r11JointLabel).map (eval (Sum.elim x q))).mulVec) := by
  obtain ⟨x,_,hx⟩ := r11_middle_common D S E hS 1 one_ne_zero
  obtain ⟨q,_,hfull⟩ := full_segmented_third 11 T
  refine ⟨x,q,common_joint_surj 11 T (r11AllMiddle D S E) r11JointLabel r11SlotsEquiv x q hx ?_⟩
  intro s j
  exact r11_third_of_full (commonThirdRaw q) ((commonThirdPoly 11 T).map (eval q)) hfull (r11SeatLabel s) j

#print axioms r11_middle_common
#print axioms r11_joint_local
end
end RectangularH3.SmallWide.Split182
