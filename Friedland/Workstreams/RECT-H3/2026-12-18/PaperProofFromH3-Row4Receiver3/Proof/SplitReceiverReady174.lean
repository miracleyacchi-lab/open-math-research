import SplitReceiverJoint174
import SplitReceiverSlice166
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split174
open Matrix MvPolynomial Submodule RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
noncomputable section

theorem common_middle_incoming (F : Frames) (x : Params → ℂ)
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (g : Fin 15) :
    Function.Surjective (fun X : Fin (m (next.symm g)) → ℂ =>
      vecMul X (labels (midRaw x) (lab roster (next.symm g)) * Hc F x g)) := by
  obtain ⟨i,rfl⟩ := next.surjective g
  rw [next.symm_apply_apply]
  let j : Pick i := Fin.castLEEmb (by fin_cases i <;> decide)
  exact incoming_of_selected (b:=66) (s:=m (next i)) (n:=m i)
    (labels (midRaw x) (lab roster i)*Hc F x (next i)) j (hP i j)

/-- A reusable actual-origin readback. At the common specialization
the third quotient columns are arbitrary, not coordinate axes. -/
def common_ready_of_joint {I : Type} [Fintype I] (g : Fin 15)
    (F : Frames) (T : ThirdFrame g) (x : Params → ℂ) (q : ThirdParams → ℂ)
    (M : I → Matrix (Fin (66-m g)) (Fin (66-m g)) Poly)
    (labz : I → Fin (66-m g) → Fin 593)
    (Y : I → Fin (66-m g) → Coords 66)
    (hF : QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (hG : eval q (commonThirdDen g T)≠0)
    (hO : ∀ i j, box (axis g) (Y i j) (commonThirdRaw q (labz i j)) ∈
      sameRaw roster next address (midRaw x) (commonThirdRaw q))
    (hY : ∀ i j, vecMul (Y i j) (Hc F x g)=((M i).map (eval x)).col j)
    (hR : Function.Surjective
      (((commonJointMatrix g T M labz).map (eval (Sum.elim x q))).mulVec)) :
    @ReceiverReady 15 66 118 593 m roster next address (midRaw x) (commonThirdRaw q) g where
  F := Hc F x g
  G := (commonThirdPoly g T).map (eval q)
  middle := hF
  third := common_third_split g T q hG
  incoming := common_middle_incoming F x hP g
  T := I × Fin (66-m g)
  Y := fun j => Y j.1 j.2
  Z := fun j => commonThirdRaw q (labz j.1 j.2)
  origins := fun j => hO j.1 j.2
  projected := by
    let A := (commonJointMatrix g T M labz).map (eval (Sum.elim x q))
    have hs : span ℂ (Set.range A.col)=⊤ := by
      rw [← Matrix.range_mulVecLin]
      exact LinearMap.range_eq_top.mpr hR
    have he := funext (fun j : I × Fin (66-m g) =>
      (common_joint_col g T M labz x q j).trans
        (congrArg (fun v : Coords (66-m g) => pair v
          (vecMul (commonThirdRaw q (labz j.1 j.2)) ((commonThirdPoly g T).map (eval q))))
          (hY j.1 j.2).symm))
    rw [he] at hs
    exact hs

#print axioms common_middle_incoming
#print axioms common_ready_of_joint
end
end RectangularH3.SmallWide.Split174
