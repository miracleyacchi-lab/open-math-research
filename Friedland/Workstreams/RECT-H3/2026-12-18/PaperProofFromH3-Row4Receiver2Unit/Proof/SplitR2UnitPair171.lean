import SplitR2UnitMiddle171
import SplitReceiver2CompactThird169
import SplitJointReceivers168

namespace RectangularH3.SmallWide.Split171
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

def r2UnitMiddleRow (s j : Fin 27) (l : Fin 66) : MvPolynomial (RawVar 593 66) ℂ :=
  rawPoly (r2Block.labels s j) l

/-- Exact column readback in both factors, in the receipt's original
order. The middle and third raw tuples each serve all 27 unit-only seats. -/
theorem r2_unit_joint_columns
    (E : Fin 39 ⊕ Fin 27 ≃ Fin 66) (T : Fin 79 ⊕ Fin 39 ≃ Fin 118)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ (x : RawVar 593 66 → ℂ) (z : RawVar 593 118 → ℂ),
      eval x den≠0 ∧
      (∀ s : Fin 27, Function.Surjective (((unitPoly r2Block E s).map (eval x)).mulVec)) ∧
      ∀ s j : Fin 27,
        ((jointReceiver (polyHead (b:=66) E (markRows own2))
          (polyHead (b:=118) T (markRows (segmentedHead 2)))
          (r2UnitMiddleRow s) (r2UnitThirdRow s)).map (eval (Sum.elim x z))).col j =
        pair (((unitPoly r2Block E s).map (eval x)).col j) (axis (r2UnitSlots s)) := by
  obtain ⟨x,hx,hr⟩ := r2_unit_middle_common E den hd
  obtain ⟨z,_,_,hz⟩ := r2_full_third_with_units T
  refine ⟨x,z,hx,hr,fun s j => ?_⟩
  rw [jointReceiver_col]
  apply congrArg₂ pair
  · simp only [r2UnitMiddleRow,rawPoly,eval_X]
    exact (unitPoly_col r2Block E s x j).symm
  · exact hz s j

#print axioms r2_unit_joint_columns
end
end RectangularH3.SmallWide.Split171
