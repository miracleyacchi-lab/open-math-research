import SplitReceiver1Span168
import SplitReceiver1ActualThird168
import SplitFullChart165

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split167
noncomputable section

def frames1 (R : Rec) (S : S0) (S' : S14) : Frames := fun g =>
  if h : g=1 then h.symm ▸ R
  else if h : g=0 then h.symm ▸ S
  else if h : g=14 then h.symm ▸ S' else defaultFrame g

theorem frames1_one (R : Rec) (S : S0) (S' : S14) : frames1 R S S' 1=R := by rw [frames1,dif_pos rfl]

structure R1Data where
  R : Rec
  S : S0
  S' : S14
  E : D14
  E' : D13
  alignE : ∀ j,outPart E j=free14 j
  alignE' : ∀ j,outPart E' j=free13 j
  x : Params → ℂ
  z : ListOf 593 118
  G : Matrix (Fin 118) (Fin 39) ℂ
  heads : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (frames1 R S S') x g)
  pivots : ∀ i (j : Pick i), (((labels (midRaw x) (lab roster i))*
    Hc (frames1 R S S') x (next i)).submatrix j id).det≠0
  third : QuotientSplit (Centered.AmbientCharge.labelRows z (segmentedHead 1)) G
  thirdAt : ∀ t : Exterior roster next 1,vecMul (z t.val) G=axis (thirdAssigned 1 t.val)
  rank : ∀ s,Function.Surjective (((receiver1Middle R S S' E E' s).map (eval x)).mulVec)

theorem r1Data_exists (R : Rec) : Nonempty R1Data := by
  obtain ⟨S,S',E,E',hE,hE',h⟩ := receiver1_common_middle R
  obtain ⟨den,hd,hgate⟩ := full_chart_gate (frames1 R S S')
  obtain ⟨p,hp,hr⟩ := h den hd
  obtain ⟨hF,hP⟩ := hgate p hp
  let T : Fin 79 ⊕ Fin 39 ≃ Fin 118 := finSumFinEquiv
  obtain ⟨q,hq,hz,_⟩ := r1_full_third_with_units T
  let z : ListOf 593 118 := fun i j => q (i,j)
  let U : Matrix (Fin 79) (Fin 118) ℂ := (markRows (segmentedHead 1)).map (eval q)
  let G : Matrix (Fin 118) (Fin 39) ℂ := (polyHead (b:=118) T (markRows (segmentedHead 1))).map (eval q)
  have hQU : G=literalHeadQuotient T U := eval_polyHead (s:=79) (b:=118) q T _
  have hU : U=Centered.AmbientCharge.labelRows z (segmentedHead 1) := by
    ext i j
    change eval q (rawPoly (segmentedHead 1 i) j)=q (segmentedHead 1 i,j)
    simp only [rawPoly,eval_X]
  have hG : QuotientSplit (Centered.AmbientCharge.labelRows z (segmentedHead 1)) G :=
    (congrArg₂ (fun (A : Matrix (Fin 79) (Fin 118) ℂ) (B : Matrix (Fin 118) (Fin 39) ℂ) =>
      QuotientSplit A B) hU hQU.symm).mp
    (literalHeadQuotient_split (s:=79) (b:=118) T U (hq.trans_ne one_ne_zero))
  exact ⟨⟨R,S,S',E,E',hE,hE',p,z,G,hF,hP,hG,hz,hr⟩⟩

#print axioms r1Data_exists
end
end RectangularH3.SmallWide.Split168
