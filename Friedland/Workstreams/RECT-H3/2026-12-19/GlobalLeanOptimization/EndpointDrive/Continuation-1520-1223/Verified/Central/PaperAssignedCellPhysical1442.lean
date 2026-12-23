import PaperAssignedCellObstruction1442
import SharedSpineSchubertIncidenceLight1159
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap MvPolynomial RectangularH3.SharedSpine
noncomputable section
variable {E H Z G W I J U D Q : Type}
variable [Fintype E] [Fintype H] [Fintype Z] [Fintype G] [Fintype W]
  [Fintype I] [Fintype J] [Fintype U] [Fintype D] [Fintype Q]
  [DecidableEq H] [DecidableEq G]

def paperGraphFrame1442 (e : H⊕Z≃E) (B : Z→H→ℂ) : Matrix E H ℂ :=
  Matrix.of (paperGraphEntry1442 e B)

omit [Fintype E] [Fintype H] [Fintype Z] in
theorem paperGraphFrame_eq1442 (e : H⊕Z≃E) (B : Z→H→ℂ) :
    paperGraphFrame1442 e B=((Matrix.fromRows (1 : Matrix H H ℂ) (Matrix.of B)).submatrix e.symm _root_.id) := by
  ext i j
  change paperGraphEntry1442 e B i j=_
  unfold paperGraphEntry1442
  rw [Matrix.submatrix_apply]
  cases e.symm i with
  | inl h => simp [Matrix.one_apply]
  | inr z => rfl

omit [Fintype E] [Fintype Z] in
theorem paperGraphFrame_injective1442 (e : H⊕Z≃E) (B : Z→H→ℂ) :
    Function.Injective (paperGraphFrame1442 e B).mulVecLin := by
  intro u v h
  funext j
  have h' := congrFun h (e (.inl j))
  simpa [paperGraphFrame1442,paperGraphEntry1442,Matrix.mulVecLin_apply,
    Matrix.mulVec,dotProduct,ite_mul] using h'

/-- Literal evaluation of a graph frame on the same physical cell. -/
theorem paperGraphVecMul1442 (e : H⊕Z≃E) (B : Z→H→ℂ) (x : E→ℂ) (h : H) :
    (x ᵥ* paperGraphFrame1442 e B) h =
      x (e (.inl h))+∑ z,B z h*x (e (.inr z)) := by
  classical
  change ∑ i,x i*paperGraphEntry1442 e B i h=_
  have he := Fintype.sum_equiv e
    (fun i=>x (e i)*paperGraphEntry1442 e B (e i) h)
    (fun i=>x i*paperGraphEntry1442 e B i h) (fun _=>rfl)
  rw [←he,Fintype.sum_sum_type]
  simp only [paperGraphEntry1442,Equiv.symm_apply_apply,mul_ite,mul_one,mul_zero]
  simp [mul_comm]

/-- The graph cell test is exactly the pairing with the original
nested graph basis vector in P_i, not an imposed extra row. -/
theorem paperCellTest_physical1442
    (e : H⊕Z≃E) (f : G⊕W≃H) (B : Z→H→ℂ) (C : W→G→ℂ)
    (x : E→ℂ) (g : G) :
    x ⬝ᵥ (paperGraphFrame1442 e B *ᵥ (paperGraphFrame1442 f C).col g)=
      paperCellTest1442 e f B C x g := by
  rw [Matrix.dotProduct_mulVec]
  change (((x ᵥ* paperGraphFrame1442 e B) ᵥ* paperGraphFrame1442 f C) g)=_
  rw [paperGraphVecMul1442,paperGraphVecMul1442]
  simp only [paperGraphVecMul1442,paperCellTest1442]

/-- The original lambda condition on the Plucker vector does
not depend on the selected normalized graph basis. -/
theorem paper_plucker_zero_change_frame1442
    (A B : Matrix E H ℂ)
    (hr : LinearMap.range B.mulVecLin≤LinearMap.range A.mulVecLin)
    (l : (H→E)→ℂ)
    (hl : ∑ s,l s*(A.submatrix s _root_.id).det=0) :
    ∑ s,l s*(B.submatrix s _root_.id).det=0 := by
  classical
  have hcol (j : H) : ∃ u : H→ℂ, A*ᵥu=B.col j := by
    have hm : B.col j∈LinearMap.range B.mulVecLin := by
      refine ⟨_root_.Pi.single j 1,?_⟩
      simp [Matrix.mulVec_single]
    exact hr hm
  choose V hV using hcol
  let C : Matrix H H ℂ := fun i j=>V j i
  have hBC : A*C=B := by
    ext i j
    exact congrFun (hV j) i
  rw [←hBC]
  have hm (s : H→E) : ((A*C).submatrix s _root_.id).det=(A.submatrix s _root_.id).det*C.det := by
    rw [Matrix.submatrix_mul A C s _root_.id _root_.id (Function.bijective_id)]
    simp [Matrix.det_mul]
  simp_rw [hm,←mul_assoc]
  rw [←Finset.sum_mul,hl,zero_mul]

/-- Extract the actual graph of P and every P_i≤P from the same
physical dual coordinate space.  Every assigned physical cell
has one owner, and each annihilator relation is the original pairing.
The lambda equation is supplied on one actual basis of P. -/
theorem paper_assigned_cell_physical_obstruction1442
    (hE : Fintype.card E=Fintype.card H+Fintype.card Z)
    (hH : Fintype.card H=Fintype.card G+Fintype.card W)
    (hQ : Fintype.card (H→E)=1+Fintype.card Q)
    (hbad : Fintype.card H*Fintype.card Z+
        Fintype.card I*Fintype.card W*Fintype.card G <
      Fintype.card D+Fintype.card I*Fintype.card J*Fintype.card G) :
    ∃ R : MvPolynomial (PaperCellOutput1442 I J U E H D) ℂ, R≠0 ∧
      ∀ (A : (I×J)⊕U→E→ℂ) (lam : D→(H→E)→ℂ)
      (P : Submodule ℂ (E→ℂ)) (Pi : I→Submodule ℂ (E→ℂ)),
      finrank ℂ P=Fintype.card H →
      (∀ i,Pi i≤P) → (∀ i,finrank ℂ (Pi i)=Fintype.card G) →
      (∀ i j y,y∈Pi i→(A (.inl (i,j)))⬝ᵥy=0) →
      (∃ F : Matrix E H ℂ, LinearMap.range F.mulVecLin=P ∧
        ∀ d,∑ s,lam d s*(F.submatrix s _root_.id).det=0) →
      eval (Sum.elim (fun t=>A t.1 t.2) (fun t=>lam t.1 t.2)) R=0 := by
  classical
  obtain ⟨R,hR,hobs⟩ := paper_assigned_cell_chart_obstruction1442
    (K:=ℂ) (I:=I) (J:=J) (U:=U) (E:=E) (H:=H) (Z:=Z) (G:=G) (W:=W) (D:=D) (Q:=Q)
    hE hH hQ hbad
  refine ⟨R,hR,?_⟩
  intro A lam P Pi hP hPi hG hAnnih hLam
  obtain ⟨e,B,hRange⟩ := submodule_has_graph_chart P hP hE
  let B' (z : Z) (h : H) := B z h
  let M := paperGraphFrame1442 e B'
  have hM : LinearMap.range M.mulVecLin=P := by
    rw [show M=paperGraphFrame1442 e B' from rfl,paperGraphFrame_eq1442]
    exact hRange
  have hMi : Function.Injective M.mulVecLin := paperGraphFrame_injective1442 _ _
  let Pi' (i : I) := (Pi i).comap M.mulVecLin
  have hmap (i : I) : (Pi' i).map M.mulVecLin=Pi i :=
    Submodule.map_comap_eq_self (by rw [hM]; exact hPi i)
  have hd (i : I) : finrank ℂ (Pi' i)=Fintype.card G := by
    let N := M.mulVecLin.comp (Pi' i).subtype
    have hinj : Function.Injective N := hMi.comp Subtype.val_injective
    have hNr : LinearMap.range N=Pi i := by
      rw [show N=M.mulVecLin.comp (Pi' i).subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
      exact hmap i
    have he := (LinearEquiv.ofInjective N hinj).finrank_eq
    rw [hNr,hG] at he
    exact he
  choose f C hC using fun i=>submodule_has_graph_chart (Pi' i) (hd i) hH
  let C' (i : I) (w : W) (g : G) := C i w g
  let N (i : I) := paperGraphFrame1442 (f i) (C' i)
  have hN (i : I) : LinearMap.range (N i).mulVecLin=Pi' i := by
    rw [show N i=paperGraphFrame1442 (f i) (C' i) from rfl,paperGraphFrame_eq1442]
    exact hC i
  let el₀ : Unit⊕Q≃(H→E) := Fintype.equivOfCardEq (by simpa [Fintype.card_sum] using hQ.symm)
  let el := el₀.trans (Equiv.swap (el₀ (.inl ())) (fun h=>e (.inl h)))
  have hel : el (.inl ())=(fun h=>e (.inl h)) := by simp [el]
  apply hobs A lam
  refine ⟨(e,f,el),B',C',hel,?_,?_⟩
  · intro i j g
    have hcol : (N i).col g∈Pi' i := by
      rw [←hN]
      exact ⟨_root_.Pi.single g 1,by simp [Matrix.mulVec_single]⟩
    have hy : M*ᵥ(N i).col g∈Pi i := hcol
    rw [←paperCellTest_physical1442]
    exact hAnnih i j _ hy
  · intro d
    obtain ⟨F,hF,hFLam⟩ := hLam
    have hle : LinearMap.range M.mulVecLin≤LinearMap.range F.mulVecLin := by rw [hM,hF]
    have h := paper_plucker_zero_change_frame1442 F M hle (lam d) (hFLam d)
    exact h

/-- Actual dense physical-record consumer for V24 (32).
The precise remaining input is simultaneous realizability of
the same record and D0 independent Plücker cuts; local separate
point choices cannot satisfy this consumer. -/
theorem paper_shared_contact_count1442
    (hE : Fintype.card E=Fintype.card H+Fintype.card Z)
    (hH : Fintype.card H=Fintype.card G+Fintype.card W)
    (hQ : Fintype.card (H→E)=1+Fintype.card Q)
    (hActual : ∀ R : MvPolynomial (PaperCellOutput1442 I J U E H D) ℂ, R≠0 →
      ∃ (A : (I×J)⊕U→E→ℂ) (lam : D→(H→E)→ℂ)
      (P : Submodule ℂ (E→ℂ)) (Pi : I→Submodule ℂ (E→ℂ)),
      finrank ℂ P=Fintype.card H ∧
      (∀ i,Pi i≤P) ∧ (∀ i,finrank ℂ (Pi i)=Fintype.card G) ∧
      (∀ i j y,y∈Pi i→(A (.inl (i,j)))⬝ᵥy=0) ∧
      (∃ F : Matrix E H ℂ, LinearMap.range F.mulVecLin=P ∧
        ∀ d,∑ s,lam d s*(F.submatrix s _root_.id).det=0) ∧
      eval (Sum.elim (fun t=>A t.1 t.2) (fun t=>lam t.1 t.2)) R≠0) :
    Fintype.card D+Fintype.card I*Fintype.card J*Fintype.card G ≤
      Fintype.card H*Fintype.card Z+
        Fintype.card I*Fintype.card W*Fintype.card G := by
  by_contra! hbad
  obtain ⟨R,hR,hvan⟩ := paper_assigned_cell_physical_obstruction1442
    (I:=I) (J:=J) (U:=U) (E:=E) (H:=H) (Z:=Z) (G:=G) (W:=W) (D:=D) (Q:=Q)
    hE hH hQ hbad
  obtain ⟨A,lam,P,Pi,hP,hPi,hG,hAnnih,hLam,hNZ⟩ := hActual R hR
  exact hNZ (hvan A lam P Pi hP hPi hG hAnnih hLam)

#print axioms paper_shared_contact_count1442

#print axioms paperGraphFrame_injective1442
#print axioms paperCellTest_physical1442
#print axioms paper_plucker_zero_change_frame1442
#print axioms paper_assigned_cell_physical_obstruction1442
end
end RectangularH3.PaperPencil
