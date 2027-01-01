import U2Split176
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]

def Holds177 (P:(σ→ℂ)→Prop):Prop:=
  ∃q:MvPolynomial σ ℂ,q≠0 ∧ ∀x,MvPolynomial.eval x q≠0→P x

theorem Holds177.get {P:(σ→ℂ)→Prop} (h:Holds177 P):∃x,P x:=by
  obtain ⟨q,nq,yes⟩:=h
  by_contra! all
  apply nq
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra neq
  exact all x (yes x neq)

theorem Holds177.and {P Q:(σ→ℂ)→Prop}
    (p:Holds177 P) (q:Holds177 Q):Holds177 (fun x=>P x ∧ Q x):=by
  obtain ⟨f,hf,u⟩:=p
  obtain ⟨g,hg,v⟩:=q
  refine ⟨f*g,mul_ne_zero hf hg,fun x h=>?_⟩
  rw [map_mul] at h
  exact ⟨u x (left_ne_zero_of_mul h),v x (right_ne_zero_of_mul h)⟩

theorem Holds177.each {P:I→(σ→ℂ)→Prop}
    (h:∀i,Holds177 (P i)):Holds177 (fun x=>∀i,P i x):=by
  choose f hf u using h
  refine ⟨∏i,f i,Finset.prod_ne_zero_iff.mpr (fun i _=>hf i),?_⟩
  intro x nz i
  rw [map_prod] at nz
  exact u i x (Finset.prod_ne_zero_iff.mp nz i (mem_univ _))

def V177 (e:(I→ℂ) ≃ₗ[ℂ] E) (x:σ→ℂ) (p:I→MvPolynomial σ ℂ):E:=
  e (fun i=>MvPolynomial.eval x (p i))

omit [Fintype I] in
theorem extend177 (e:(I→ℂ) ≃ₗ[ℂ] E) (S:(σ→ℂ)→Set E) (x:σ→ℂ)
    (h:∀v∈S x,∃p:I→MvPolynomial σ ℂ,V177 e x p=v ∧ ∀y,V177 e y p∈span ℂ (S y))
    (v:E) (hv:v∈span ℂ (S x)):
    ∃p:I→MvPolynomial σ ℂ,V177 e x p=v ∧ ∀y,V177 e y p∈span ℂ (S y):=by
  induction hv using Submodule.span_induction with
  | mem v hv=>exact h v hv
  | zero=>
    have z (y:σ→ℂ):V177 e y (fun _=>0)=0:=by simp [V177,show (fun _:I=>(0:ℂ))=0 by rfl]
    exact ⟨_,z x,fun y=>by rw [z];exact zero_mem _⟩
  | add v w _ _ ih iw=>
    obtain ⟨p,eq,vp⟩:=ih
    obtain ⟨q,eq',wq⟩:=iw
    have a (y:σ→ℂ):V177 e y (p+q)=V177 e y p+V177 e y q:=by
      unfold V177
      rw [←map_add]
      apply congrArg e
      funext i
      simp
    exact ⟨p+q,by rw [a,eq,eq'],fun y=>by rw [a];exact add_mem (vp y) (wq y)⟩
  | smul c v _ ih=>
    obtain ⟨p,eq,vp⟩:=ih
    have a (y:σ→ℂ):V177 e y (fun i=>MvPolynomial.C c*p i)=c • V177 e y p:=by
      unfold V177
      rw [←map_smul]
      apply congrArg e
      funext i
      simp
    exact ⟨fun i=>MvPolynomial.C c*p i,by rw [a,eq],fun y=>by rw [a];exact smul_mem _ c (vp y)⟩

#print axioms extend177
end
end RectangularH3.U2Jan
