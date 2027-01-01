import U2Rows102
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P h:ℕ} {I:Type} [Fintype I] [DecidableEq I]

def putRows103 (q:Fin P↪I) (R:Matrix (Fin P) (Fin P) ℂ) (i:Fin P) :=
  put102 q (R i)

omit [Fintype I] in
theorem decode103 (q:Fin P↪I) (A B:Matrix (Fin P) (Fin P) ℂ)
    (hab:A*B=1) (j:Fin P) (k:I):
    (∑i,A j i * putRows103 q B i k)=if q j=k then 1 else 0:=by
  let v:=fun t=>if q t=k then (1:ℂ) else 0
  have eq (i):putRows103 q B i k=(B *ᵥ v) i:=by
    simp [putRows103,put102,Matrix.mulVec,dotProduct,v]
  simp_rw [eq]
  change (A *ᵥ B *ᵥ v) j=v j
  rw [Matrix.mulVec_mulVec,hab,Matrix.one_mulVec]

theorem draw103 (q:Fin P↪I) (A B:Matrix (Fin P) (Fin P) ℂ)
    (hab:B*A=1) (Y:Fin P→Fin K→ℂ) (D:I→Fin K→ℂ)
    (eq:∀j,D (q j)=∑i,A j i • Y i) (i:Fin P):
    (∑k,putRows103 q B i k • D k)=Y i:=by
  unfold putRows103
  rw [pairV102]
  funext b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq]
  let v:=fun j=>Y j b
  change (B *ᵥ A *ᵥ v) i=v i
  rw [Matrix.mulVec_mulVec,hab,Matrix.one_mulVec]

def Ready103 (q:Fin P↪I) (p:Fin h↪Fin P) (W:Fin h→Fin P→ℂ)
    (Y:Fin P→Fin K→ℂ) (T:Fin P→I→ℂ) (D:Fin P→Fin K→ℂ):Prop:=
  LinearIndependent ℂ T ∧
  (∀j k,(∑i,W j i * T i k)=if q (p j)=k then 1 else 0) ∧
  (∀D':I→Fin K→ℂ,(∀j,D' (q j)=D j)→∀i,(∑k,T i k • D' k)=Y i)

theorem assign103 (q:Fin P↪I) (p:Fin h↪Fin P) (W:Fin h→Fin P→ℂ)
    (Y:Fin P→Fin K→ℂ) (hw:LinearIndependent ℂ W):
    ∃T D,Ready103 q p W Y T D:=by
  obtain ⟨A,ha,row⟩:=complete102 p W hw
  have h1:=Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha)
  have h2:=Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha)
  have li:=Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_ne_zero_of_left_inverse h1)
  refine ⟨putRows103 q A⁻¹,fun j=>∑i,A j i • Y i,?_,?_,?_⟩
  · exact li.map' (put102 q) (LinearMap.ker_eq_bot.mpr (inj102 q))
  · intro j k
    rw [←row j]
    exact decode103 q A A⁻¹ h1 _ _
  exact fun D eq=>draw103 q A A⁻¹ h2 Y D eq

theorem adj103 (C:Matrix I I ℂ) (w:I→ℂ) (j:I)
    (h:∀k,(∑i,w i*C i k)=if j=k then 1 else 0) (k:I):
    C.det*w k=C.adjugate j k:=by
  have h':w ᵥ* C=Pi.single j 1:=by
    funext t
    rw [Matrix.vecMul,dotProduct,h]
    simp [Pi.single_apply,eq_comm]
  have ht:=congrArg (fun v=>v ᵥ* C.adjugate) h'
  change (w ᵥ* C) ᵥ* C.adjugate=(Pi.single j 1: I→ℂ) ᵥ* C.adjugate at ht
  rw [Matrix.vecMul_vecMul,Matrix.mul_adjugate,Matrix.vecMul_smul,Matrix.vecMul_one,
      Matrix.single_vecMul,one_smul] at ht
  exact congrFun ht k

#print axioms assign103
#print axioms adj103
end
end RectangularH3.U2Jan
