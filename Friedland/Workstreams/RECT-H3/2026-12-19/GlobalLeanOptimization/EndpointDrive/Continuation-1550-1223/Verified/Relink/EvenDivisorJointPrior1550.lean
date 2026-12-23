import EvenDivisorMarkedGeneric1520
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Source weight and ordinary compensation, together, are the actual
homogeneous kernel of the prior receiving tests. The last receiver uses
the source component only. -/
abbrev PriorCols1550 (m q:ℕ) := Fin m ⊕ (Fin q × Fin 2)
abbrev PriorRows1550 (B q k:ℕ) := Fin B ⊕ (Fin q × Fin k)

def priorTest1550 {K:Type*} [CommRing K] {m B q k:ℕ}
    (t:Fin m→K) (Y:Matrix (Fin B) (Fin m) K)
    (G:Fin q→Matrix (Fin k) (Fin 2×Fin B) K) (i:Fin m):
    Matrix (PriorRows1550 B q k) (PriorCols1550 m q) K :=
  fun row col => match row,col with
  | .inl b,.inl j=>Y b j
  | .inl _,.inr _=>0
  | .inr (g,r),.inl j=>(∑ b,G g r (0,b)*Y b j)*t j
  | .inr (g,r),.inr (g',h)=>if g=g' then ∑ b,G g r (h,b)*Y b i else 0

theorem priorTest_map1550 {K L:Type*} [CommRing K] [CommRing L]
    {m B q k:ℕ} (φ:K→+*L) (t:Fin m→K) (Y:Matrix (Fin B) (Fin m) K)
    (G:Fin q→Matrix (Fin k) (Fin 2×Fin B) K) (i:Fin m):
    (priorTest1550 t Y G i).map φ=priorTest1550 (φ∘t) (Y.map φ) (fun g=>(G g).map φ) i := by
  ext r c
  rcases r with b|⟨g,r⟩ <;> rcases c with j|⟨g',h⟩
  all_goals try simp [priorTest1550,Matrix.map_apply,map_sum,map_mul,Function.comp_apply]
  by_cases hg:g=g' <;> simp [hg]

/-- Literal kernel equation includes Yw=0 plus all prior equations
P1*Ydiag(t)w + c1 P1 y_i + c2 P2 y_i =0. -/
theorem priorTest_read1550 {K:Type*} [CommRing K] {m B q k:ℕ}
    (t:Fin m→K) (Y:Matrix (Fin B) (Fin m) K)
    (G:Fin q→Matrix (Fin k) (Fin 2×Fin B) K) (i:Fin m)
    (v:PriorCols1550 m q→K) :
    (priorTest1550 t Y G i).mulVec v =
      Sum.elim (Y.mulVec (v∘Sum.inl))
        (fun (gr:Fin q×Fin k) =>
          (∑ b,G gr.1 gr.2 (0,b)*(Y.mulVec (fun j=>t j*v (.inl j)) b)) +
          ∑ h:Fin 2,(∑ b,G gr.1 gr.2 (h,b)*Y b i)*v (.inr (gr.1,h))) := by
  classical
  funext row
  rcases row with b|⟨g,r⟩
  · simp [Matrix.mulVec,dotProduct, priorTest1550,Fintype.sum_sum_type]
  · simp only [Matrix.mulVec,dotProduct,priorTest1550,Fintype.sum_sum_type,Sum.elim_inr]
    rw [Fintype.sum_prod_type]
    congr 1
    · calc
        _=∑ j:Fin m,∑ b:Fin B,G g r (0,b)*(Y b j*(t j*v (.inl j))) := by
          apply Finset.sum_congr rfl;intro j _
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl;intro b _;ring
        _=_:=by rw [Finset.sum_comm];simp only [Finset.mul_sum]
    · simp only [ite_mul,zero_mul]
      rw [Finset.sum_eq_single g]
      · simp
      · intro g' _ hn
        simp [Ne.symm hn]
      · simp

/-- Polynomial kernel correction with arbitrary finite label types.
The fixed right inverse at the common source is retained exactly. -/
def jointCorrect1550 {K:Type*} [CommRing K] {I J:Type*}
    [Fintype I] [Fintype J] [DecidableEq I]
    (A:Matrix I J K) (C:Matrix J I K) (v:J→K) : J→K :=
  (A*C).det • v-C.mulVec ((A*C).adjugate.mulVec (A.mulVec v))

theorem jointCorrect_kernel1550 {K:Type*} [CommRing K] {I J:Type*}
    [Fintype I] [Fintype J] [DecidableEq I]
    (A:Matrix I J K) (C:Matrix J I K) (v:J→K) :
    A.mulVec (jointCorrect1550 A C v)=0 := by
  unfold jointCorrect1550
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,sub_self]

theorem jointCorrect_fixed1550 {K:Type*} [CommRing K] {I J:Type*}
    [Fintype I] [Fintype J] [DecidableEq I]
    (A:Matrix I J K) (C:Matrix J I K) (v:J→K) (hC:A*C=1) (hv:A.mulVec v=0) :
    jointCorrect1550 A C v=v := by
  simp only [jointCorrect1550,hC,Matrix.det_one,one_smul,hv,Matrix.mulVec_zero,sub_zero]

theorem jointCorrect_map1550 {K L:Type*} [CommRing K] [CommRing L]
    {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (φ:K→+*L) (A:Matrix I J K) (C:Matrix J I K) (v:J→K) :
    (fun j=>φ (jointCorrect1550 A C v j))=
      jointCorrect1550 (A.map φ) (C.map φ) (φ∘v) := by
  funext i
  simp only [jointCorrect1550,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,Function.comp_apply]
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul]
  congr 1
  have h1 : φ∘(A.mulVec v)=(A.map φ).mulVec (φ∘v) := by
    funext i
    exact RingHom.map_mulVec φ A v i
  have h2 : φ∘((A*C).adjugate.mulVec (A.mulVec v))=
      ((A.map φ)*(C.map φ)).adjugate.mulVec ((A.map φ).mulVec (φ∘v)) := by
    funext i
    change φ (((A*C).adjugate.mulVec (A.mulVec v)) i)=_
    rw [RingHom.map_mulVec]
    have hadj:((A*C).adjugate).map φ=((A*C).map φ).adjugate:=RingHom.map_adjugate φ _
    rw [hadj,Matrix.map_mul,h1]
  rw [RingHom.map_mulVec,h2]
#print axioms priorTest_map1550
#print axioms priorTest_read1550
#print axioms jointCorrect_kernel1550
#print axioms jointCorrect_fixed1550
#print axioms jointCorrect_map1550
end
end RectangularH3.EvenDivisor
