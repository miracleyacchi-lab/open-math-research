import SplitR1UnitProof168
import SplitReceiver1Nested167

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial RectangularH3.FirstAxes.SixOne
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split167
noncomputable section

abbrev R1Seat := Tag ⊕ Fin 28

def receiver1Middle (R : Rec) (S : S0) (S' : S14) (E : D14) (E' : D13) :
    R1Seat → Matrix (Fin 26) (Fin 26) P :=
  Sum.elim (receiver1Nested R S S' E E') (unitPoly r1block R)

theorem receiver1_common_middle (R : Rec) :
    ∃ (S : S0) (S' : S14) (E : D14) (E' : D13),
      (∀ j, RectangularH3.Packet.outPart E j=free14 j) ∧
      (∀ j, RectangularH3.Packet.outPart E' j=free13 j) ∧
      ∀ den : P, den≠0 → ∃ p : RawVar 593 66 → ℂ, eval p den≠0 ∧
        ∀ s : R1Seat, Function.Surjective (((receiver1Middle R S S' E E' s).map (eval p)).mulVec) := by
  obtain ⟨S,S',E,E',hE,hE',h⟩ := receiver1_nested_locals R
  refine ⟨S,S',E,E',hE,hE',fun den hd =>
    normalized_common_receiver_open (receiver1Middle R S S' E E') ?_ hd⟩
  intro s
  rcases s with t|i
  · obtain ⟨p,hp⟩ := h t
    refine ⟨p,?_⟩
    change Function.Surjective ((receiver1Nested R S S' E E' t).map (eval p)).mulVec
    rw [hp]
    exact fun x => ⟨x,Matrix.one_mulVec x⟩
  · exact unitPoly_local r1block R i

#print axioms receiver1_common_middle
end
end RectangularH3.SmallWide.Split168
