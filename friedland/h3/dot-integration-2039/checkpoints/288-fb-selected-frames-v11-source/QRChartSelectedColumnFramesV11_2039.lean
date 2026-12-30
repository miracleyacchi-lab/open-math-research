import QRChartGraphPivotsV9_2039

/- SOURCE candidate: choose actual unchanged columns from the joined
row equations, never a polynomial-variable linear combination. The
only selected data are finite coordinate indices. -/
namespace FAHall2039
open Matrix Module Submodule LinearMap
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Select an independent finite sublist from the GIVEN spanning family
    by adding an actual vector outside the previous span. -/
theorem qrIndependentSublist2039 {I V:Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (v:I→V) (n:ℕ)
    (size:n≤finrank ℂ ↥(span ℂ (Set.range v))) :
    ∃f:Fin n→I,LinearIndependent ℂ (v ∘ f) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨f,li⟩:=ih (Nat.le_trans (Nat.le_succ n) size)
    let W:=span ℂ (Set.range (v∘f))
    have dimW:finrank ℂ ↥W=n:=by simpa only [W,Fintype.card_fin] using finrank_span_eq_card li
    have extra:∃i:I,v i∉W:=by
      by_contra! no
      have inc:span ℂ (Set.range v)≤W:=span_le.mpr (by rintro _ ⟨i,rfl⟩;exact no i)
      have le:=Submodule.finrank_mono inc
      omega
    obtain ⟨i,hi⟩:=extra
    let e:Fin (n+1)→I:=Fin.cases i f
    refine ⟨e,Fintype.linearIndependent_iff.mpr ?_⟩
    intro coeff zero
    have tot:coeff 0 • v i+(∑j:Fin n,coeff j.succ • v (f j))=0:=by
      simpa [Function.comp_def,e,Fin.sum_univ_succ] using zero
    let sum:V:=∑j:Fin n,coeff j.succ • v (f j)
    have mem:sum∈W:=by
      apply Submodule.sum_mem
      intro j _hj
      exact Submodule.smul_mem W _ (subset_span ⟨j,rfl⟩)
    have he:coeff 0 • v i = -sum := eq_neg_of_add_eq_zero_left tot
    have k0:coeff 0=0:=by
      by_contra ne
      have nmem:coeff 0 • v i∈W:=he.symm ▸ W.neg_mem mem
      have m':(coeff 0)⁻¹ • (coeff 0 • v i)∈W:=W.smul_mem _ nmem
      rw [smul_smul,inv_mul_cancel₀ ne,one_smul] at m'
      exact hi m'
    have rest:∑j:Fin n,coeff j.succ • (v∘f) j=0:=by
      simpa only [k0,zero_smul,zero_add,Function.comp_apply] using tot
    have old:=Fintype.linearIndependent_iff.mp li (fun j=>coeff j.succ) rest
    intro j
    exact Fin.cases k0 (fun j=>old j) j

/-- For a joined family, select 2g−d unchanged columns, where d is the
    actual intersection dimension, by the ordinary span dimension law. -/
theorem qrJoinedIndependentColumns2039 {E G:Type} [Fintype E] [Fintype G]
    (L R:Matrix E G ℂ) (CL CR:Submodule ℂ (E→ℂ))
    (rL:range L.mulVecLin=CL) (rR:range R.mulVecLin=CR)
    (dimL:finrank ℂ ↥CL=Fintype.card G) (dimR:finrank ℂ ↥CR=Fintype.card G):
    let d:=finrank ℂ ↥(CL⊓CR)
    ∃ sel:Fin (2*Fintype.card G-d)→G⊕G,
      LinearIndependent ℂ ((Sum.elim L.col R.col) ∘ sel) := by
  classical
  intro d
  let v:G⊕G→E→ℂ:=Sum.elim L.col R.col
  have eqR:Set.range v=Set.range L.col∪Set.range R.col:=by
    ext x
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
  have eqS:span ℂ (Set.range v)=CL⊔CR:=by
    rw [eqR,span_union,←Matrix.range_mulVecLin,←Matrix.range_mulVecLin,rL,rR]
  have eq:=Submodule.finrank_sup_add_finrank_inf_eq CL CR
  rw [dimL,dimR] at eq
  have size:2*Fintype.card G-d≤finrank ℂ ↥(span ℂ (Set.range v)):=by
    rw [eqS]
    change 2*Fintype.card G-finrank ℂ ↥(CL⊓CR)≤_
    omega
  exact qrIndependentSublist2039 v _ size

/-- A linearly independent family of actual rows gives an injective
    transpose multiplication; proof by the true scalar relation. -/
theorem qrActualRowsInjectiveTranspose2039 {E I:Type} [Fintype E] [Fintype I]
    (C:Matrix I E ℂ) (li:LinearIndependent ℂ C.row):
    Function.Injective C.transpose.mulVec:=by
  intro x y xy
  have rel:∑i:I,(x i-y i) • C.row i=0:=by
    funext j
    have h:=congrFun xy j
    change (∑i,C i j*x i)=(∑i,C i j*y i) at h
    simp only [Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑i:I,(x i-y i)*C i j)=0
    have ex:(∑i:I,x i*C i j)=(∑i:I,C i j*x i):=
      Finset.sum_congr rfl (fun i _=>mul_comm (x i) (C i j))
    have ey:(∑i:I,y i*C i j)=(∑i:I,C i j*y i):=
      Finset.sum_congr rfl (fun i _=>mul_comm (y i) (C i j))
    simp only [sub_mul,Finset.sum_sub_distrib]
    rw [ex,ey,h,sub_self]
  have kill:=Fintype.linearIndependent_iff.mp li (fun i=>x i-y i) rel
  funext i
  exact sub_eq_zero.mp (kill i)

/-- Normalize each given owner intersection INSIDE the same actual
    enlarged frame. Its pullback dimension is exactly retained. -/
theorem qrOwnerSubspaceInsideFrame2039 {E H G W:Type}
    [Fintype E] [Fintype H] [Fintype G] [Fintype W]
    [DecidableEq H] [DecidableEq G]
    (F:Matrix E H ℂ) (Z C:Submodule ℂ (E→ℂ))
    (inj:Function.Injective F.mulVecLin) (ran:range F.mulVecLin=Z)
    (inc:C≤Z) (dim:finrank ℂ ↥C=Fintype.card G)
    (card:Fintype.card H=Fintype.card G+Fintype.card W):
    ∃ (e:G⊕W≃H) (B:Matrix W G ℂ),
      range (F*qrGraphFrameRing2039 e B).mulVecLin=C := by
  classical
  let S:=Submodule.comap F.mulVecLin C
  have mapEq:S.map F.mulVecLin=C:=by
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact hy
    · intro x hx
      have xran: x∈range F.mulVecLin:=ran.symm ▸ inc hx
      obtain ⟨y,hy⟩:=xran
      exact ⟨y,by change F.mulVecLin y∈C;rw [hy];exact hx,hy⟩
  have dimS:finrank ℂ ↥S=Fintype.card G:=(Submodule.equivMapOfInjective F.mulVecLin inj S).finrank_eq.trans
    (by rw [mapEq];exact dim)
  obtain ⟨e,B,h⟩:=qrSubmoduleGraph2039 S dimS card
  refine ⟨e,B,?_⟩
  rw [Matrix.mulVecLin_mul,LinearMap.range_comp,h]
  exact mapEq

#print axioms qrIndependentSublist2039
#print axioms qrJoinedIndependentColumns2039
#print axioms qrActualRowsInjectiveTranspose2039
#print axioms qrOwnerSubspaceInsideFrame2039
end
end FAHall2039
