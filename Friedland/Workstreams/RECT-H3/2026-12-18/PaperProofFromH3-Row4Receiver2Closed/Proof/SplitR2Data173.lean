import SplitR2NestedCommon172
import SplitR2NestedCoreOrigin172
import SplitR2BankRank172
import SplitFullChart165
import SplitReceiver2NestedThird170

namespace RectangularH3.SmallWide.Split171
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split167
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

def r2S0 (D : R2FrozenReceiverFrame) : S0 :=
  r2SuccessorAtWidth D 39 (by decide) (by decide)

def r2S1 (D : R2FrozenReceiverFrame) : S14 :=
  r2SuccessorAtWidth D 40 (by decide) (by decide)

def r2Frames (D : R2FrozenReceiverFrame) : Frames := fun g =>
  if h : g=2 then h.symm ▸ D
  else if h : g=0 then h.symm ▸ r2S0 D
  else if h : g=1 then h.symm ▸ r2S1 D
  else defaultFrame g

theorem r2_frames_zero (D : R2FrozenReceiverFrame) : r2Frames D 0 = r2S0 D := rfl
theorem r2_frames_one (D : R2FrozenReceiverFrame) : r2Frames D 1 = r2S1 D := rfl
theorem r2_frames_two (D : R2FrozenReceiverFrame) : r2Frames D 2 = D := rfl

theorem r2_chart_shape (j : Fin 12) :
    let X := r2EmbeddingData j
    if X.base=0 then X.m=39 ∧ X.s=40 else X.m=40 ∧ X.s=39 := by
  fin_cases j <;> decide +kernel

def r2FixedE (E0 : D0) (E14 : D14) (j : Fin 12) : R2FrozenDonorFrame j :=
  if h : (r2EmbeddingData j).base=0 then
    let h' := if_pos h ▸ r2_chart_shape j
    (by change Fin (66-(r2EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r2EmbeddingData j).m; rw [h'.1,h'.2]; exact E0)
  else
    let h' := if_neg h ▸ r2_chart_shape j
    (by change Fin (66-(r2EmbeddingData j).s) ⊕ Fin 13 ≃ Fin (r2EmbeddingData j).m; rw [h'.1,h'.2]; exact E14)

theorem r2_fixed_charts (D : R2FrozenReceiverFrame) (E0 : D0) (E14 : D14) (j : Fin 12) :
    if (r2EmbeddingData j).base=0 then
      HEq (r2FixedS D j) (r2S1 D) ∧ HEq (r2FixedE E0 E14 j) E0
    else HEq (r2FixedS D j) (r2S0 D) ∧ HEq (r2FixedE E0 E14 j) E14 := by
  fin_cases j <;> constructor <;> rfl

structure R2Data where
  D : R2FrozenReceiverFrame
  E0 : D0
  E14 : D14
  alignE0 : ∀ j, outPart E0 j=free0 j
  alignE14 : ∀ j, outPart E14 j=free14 j
  x : Params → ℂ
  z : ListOf 593 118
  G : Matrix (Fin 118) (Fin 39) ℂ
  heads : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc (r2Frames D) x g)
  pivots : ∀ i (j : Pick i), (((labels (midRaw x) (lab roster i))*
    Hc (r2Frames D) x (next i)).submatrix j id).det≠0
  third : QuotientSplit (Centered.AmbientCharge.labelRows z (segmentedHead 2)) G
  thirdAt : ∀ t : Exterior roster next 2,vecMul (z t.val) G=axis (thirdAssigned 2 t.val)
  rank : ∀ s, Function.Surjective
    (((r2AllMiddle D (r2FixedS D) (r2FixedE E0 E14) s).map (eval x)).mulVec)

theorem r2Data_exists (D : R2FrozenReceiverFrame) : Nonempty R2Data := by
  let b0 : Fin 13 ↪ Fin 39 := ⟨free0, by
    intro i j h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change 26+i.val=26+j.val at h'
    omega⟩
  obtain ⟨E0,hE0⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) b0
  obtain ⟨E14,hE14⟩ := packet_pivot_equiv97 (show 27+13=40 by decide) free14
  obtain ⟨den,hd,hgate⟩ := full_chart_gate (r2Frames D)
  obtain ⟨p,hp,hr⟩ := r2_all_middle_common D (r2FixedS D) (r2FixedE E0 E14)
    (r2_fixed_disj D) den hd
  obtain ⟨hF,hP⟩ := hgate p hp
  let T : Fin 79 ⊕ Fin 39 ≃ Fin 118 := finSumFinEquiv
  obtain ⟨q,hq,hz,_,_⟩ := r2_full_third_with_units_and_nested T
  let z : ListOf 593 118 := fun i j => q (i,j)
  let U : Matrix (Fin 79) (Fin 118) ℂ := (markRows (segmentedHead 2)).map (eval q)
  let G : Matrix (Fin 118) (Fin 39) ℂ := (polyHead (b:=118) T (markRows (segmentedHead 2))).map (eval q)
  have hQU : G=literalHeadQuotient T U := eval_polyHead (s:=79) (b:=118) q T _
  have hU : U=Centered.AmbientCharge.labelRows z (segmentedHead 2) := by
    ext i j
    change eval q (rawPoly (segmentedHead 2 i) j)=q (segmentedHead 2 i,j)
    simp only [rawPoly,eval_X]
  have hG : QuotientSplit (Centered.AmbientCharge.labelRows z (segmentedHead 2)) G :=
    (congrArg₂ (fun (A : Matrix (Fin 79) (Fin 118) ℂ) (B : Matrix (Fin 118) (Fin 39) ℂ) =>
      QuotientSplit A B) hU hQU.symm).mp
    (literalHeadQuotient_split (s:=79) (b:=118) T U (hq.trans_ne one_ne_zero))
  exact ⟨⟨D,E0,E14,hE0,hE14,p,z,G,hF,hP,hG,hz,hr⟩⟩

#print axioms r2_fixed_charts
#print axioms r2Data_exists
end
end RectangularH3.SmallWide.Split171
