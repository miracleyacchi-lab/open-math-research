import SplitFullChart165
import SplitReceiverAligned165
import SplitNestedThird164
import SplitCommon154

namespace RectangularH3.SmallWide.Split165
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split164 RectangularH3.SmallWide.Split164.Pilot2527
open RectangularH3.SmallWide.Split160.Pilot09
noncomputable section

structure Receiver0Data where
  A : Fin 40 ⊕ Fin 26 ≃ Fin 66
  B : RecFrame
  E : Fin 26 ⊕ Fin 14 ≃ Fin 40
  D : DonorFrame
  alignE : ∀ j, outPart E j = Split160.Pilot09.fixed j
  alignD : ∀ j, outPart D j = Pilot2527.fixed j
  p : Params → ℂ
  z : ListOf 593 118
  G : Matrix (Fin 118) (Fin 39) ℂ
  heads : ∀ g, QuotientSplit (labels (midRaw p) (lab roster g)) (Hc (frames A B) p g)
  pivots : ∀ i (j : Pick i), (((labels (midRaw p) (lab roster i))*
    Hc (frames A B) p (next i)).submatrix j id).det≠0
  third : QuotientSplit (Centered.AmbientCharge.labelRows z thirdHead) G
  thirdAt : ∀ t : Exterior roster next 0,vecMul (z t.val) G=axis (thirdAssigned 0 t.val)
  rank : ∀ s,Function.Surjective (((receiver39 A B E D s).map (eval p)).mulVec)

theorem receiver0Data_exists : Nonempty Receiver0Data := by
  obtain ⟨A,B,E,D,hE,hD,h⟩ := receiver39_aligned_middle
  obtain ⟨den,hd,hgate⟩ := full_chart_gate (frames A B)
  obtain ⟨p,hp,hr⟩ := h den hd
  obtain ⟨hF,hP⟩ := hgate p hp
  let T : Fin 79 ⊕ Fin 39 ≃ Fin 118 := finSumFinEquiv
  obtain ⟨q,hq,hz,_⟩ := receiver0_full_third_with_all_nested T
  let z : ListOf 593 118 := fun i j => q (i,j)
  let U : Matrix (Fin 79) (Fin 118) ℂ := (markRows thirdHead).map (eval q)
  let G : Matrix (Fin 118) (Fin 39) ℂ := (polyHead (b:=118) T (markRows thirdHead)).map (eval q)
  have hQU : G=literalHeadQuotient T U := eval_polyHead (s:=79) (b:=118) q T _
  have hU : U=Centered.AmbientCharge.labelRows z thirdHead := by
    ext i j
    change eval q (rawPoly (thirdHead i) j)=q (thirdHead i,j)
    simp only [rawPoly,eval_X]
  have hG : QuotientSplit (Centered.AmbientCharge.labelRows z thirdHead) G :=
    (congrArg₂ (fun (A : Matrix (Fin 79) (Fin 118) ℂ) (B : Matrix (Fin 118) (Fin 39) ℂ) =>
      QuotientSplit A B) hU hQU.symm).mp
    (literalHeadQuotient_split (s:=79) (b:=118) T U (hq.trans_ne one_ne_zero))
  exact ⟨⟨A,B,E,D,hE,hD,p,z,G,hF,hP,hG,hz,hr⟩⟩

theorem receiver0_incoming (W : Receiver0Data) :
    Function.Surjective (fun X : Fin (m (next.symm 0)) → ℂ =>
      vecMul X (labels (midRaw W.p) (lab roster (next.symm 0)) * Hc (frames W.A W.B) W.p 0)) := by
  let j : Pick 14 := Fin.castLEEmb (by decide)
  have hj : (((labels (midRaw W.p) (lab roster 14))*Hc (frames W.A W.B) W.p 0).submatrix
      (j : Fin 27 ↪ Fin 40) id).det≠0 := W.pivots 14 j
  exact incoming_of_selected (b:=66) (s:=39) (n:=40) _ j hj

#print axioms receiver0Data_exists
#print axioms receiver0_incoming
end
end RectangularH3.SmallWide.Split165
