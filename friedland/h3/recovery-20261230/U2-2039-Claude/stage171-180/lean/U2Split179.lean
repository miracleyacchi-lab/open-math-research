import U2Split178
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

def RV179 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (u:ι) (W:ι→MvPolynomial σ ℂ)
    (g:Fin a) (i:Fin b):MvPolynomial σ ℂ:=
  C (ev (dst u) g) * (∑ j, (if j≠u ∧ lc j=lc u
    then W j * C ((vsc j-vsc u)/(uo j-uo u)) else 0) * Y j i) +
  C (v u g) * (∑ j, (-(W j * C ((lc j-lc u)⁻¹))) * Y j i)

theorem rv179 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (u:ι) (W:ι→MvPolynomial σ ℂ)
    (g:Fin a) (x:σ→ℂ):
    evV x (RV179 lc uo vsc dst v Y u W g)=
      route174 lc uo vsc dst v (fun j=>evV x (Y j)) u (fun j=>eval x (W j)) g:=by
  funext i
  simp only [evV,RV179,route174,jvec,star173,map_add,map_mul,map_sum,map_neg,
    eval_C,apply_ite (eval x),map_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,div_eq_mul_inv]

omit [Fintype ι] [DecidableEq ι] in
theorem first179 (Y:ι→Fin b→MvPolynomial σ ℂ) (s t:Set ι)
    (hx:∃x:σ→ℂ,span ℂ ((fun u=>evV x (Y u)) '' s) ⊔
       span ℂ ((fun u=>evV x (Y u)) '' t)=⊤):
    Holds177 (fun x=>span ℂ ((fun u=>evV x (Y u)) '' s) ⊔
      span ℂ ((fun u=>evV x (Y u)) '' t)=⊤):=by
  obtain ⟨x,hx⟩:=hx
  simp only [←span_union,←Set.image_union] at hx ⊢
  refine top178 (LinearEquiv.refl ℂ (Fin b→ℂ))
    (fun z=>(fun u=>evV z (Y u)) '' (s ∪ t)) x hx ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨Y u,rfl,fun z=>subset_span ⟨u,hu,rfl⟩⟩

def fam179 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (Z:ι→Fin c→MvPolynomial σ ℂ)
    (pt:κ→ι) (toG:κ→Fin a) (W:κ→ι→MvPolynomial σ ℂ) (g:Fin a) (x:σ→ℂ):=
  family176 blk nxt lc uo vsc dst v (fun u=>evV x (Y u)) (fun u=>evV x (Z u))
    pt toG (fun k j=>eval x (W k j)) g

theorem one179 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (Z:ι→Fin c→MvPolynomial σ ℂ)
    (pt:κ→ι) (toG:κ→Fin a) (W:κ→ι→MvPolynomial σ ℂ) (g:Fin a)
    (hx:∃x,span ℂ (fam179 blk nxt lc uo vsc dst v Y Z pt toG W g x)=⊤):
    Holds177 (fun x=>span ℂ (fam179 blk nxt lc uo vsc dst v Y Z pt toG W g x)=⊤):=by
  obtain ⟨x,hx⟩:=hx
  refine top178 (curryE b c) _ x hx ?_
  have vec (P:Fin b→MvPolynomial σ ℂ) (Q:Fin c→MvPolynomial σ ℂ) (z:σ→ℂ):
      V177 (curryE b c) z (tensP P Q)=tens (evV z P) (evV z Q):=by
    funext i j
    exact eval_tensP z P Q (i,j)
  have co {n:Nat} (w:Fin n→ℂ) (z:σ→ℂ):evV z (fun i=>C (w i))=w:=by
    funext i;simp [evV]
  rintro _ (((⟨t,ht,γ,rfl⟩|⟨t,ht,β,rfl⟩)|⟨t,rfl⟩)|⟨k,hk,rfl⟩)
  · refine ⟨tensP (Y t) (fun i=>C (γ i)),by rw [vec,co],fun z=>subset_span ?_⟩
    exact .inl (.inl (.inl ⟨t,ht,γ,by rw [vec,co]⟩))
  · refine ⟨tensP (fun i=>C (β i)) (Z t),by rw [vec,co],fun z=>subset_span ?_⟩
    exact .inl (.inl (.inr ⟨t,ht,β,by rw [vec,co]⟩))
  · refine ⟨tensP (Y t) (Z t),vec _ _ _,fun z=>subset_span ?_⟩
    exact .inl (.inr ⟨t,vec _ _ z⟩)
  refine ⟨tensP (RV179 lc uo vsc dst v Y (pt k) (W k) g) (Z (pt k)),
    by rw [vec,rv179],fun z=>subset_span ?_⟩
  exact .inr ⟨k,hk,by rw [vec,rv179]⟩

#print axioms one179
end
end RectangularH3.U2Jan
