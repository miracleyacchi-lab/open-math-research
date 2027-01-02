import U2Select78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2900000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Open78
variable {σ ι:Type} {q:ℕ} {B:Site}

theorem varying [Fintype ι] (h:B.Ok) (A:Local (Poly σ) B)
    (Y:Points B ι q → Fin B.K → Poly σ) (Z:Points B ι q → C B.l)
    (inj:∀ x,Function.Injective (A.ev x).M.s)
    (pt:∃ x,Covers h (A.ev x) (atU Y x) Z) :
    Often fun x=>Covers h (A.ev x) (atU Y x) Z := by
  let G:=Sum.elim (spare Y) (rest Y)
  let H:Points B ι q → Fin B.l → Poly σ:=fun j k=>MvPolynomial.C (Z j k)
  let P:=Repeat.Fill.Shared.adapt (replaceY A Y) H
  let R:=bulkMat h P G (tailZ H)
  have eqG (x:σ → ℂ):atU G x=Sum.elim (spare (atU Y x)) (rest (atU Y x)):=by
    funext j;cases j <;> rfl
  have eqH (x:σ → ℂ):atU H x=Z:=by ext;simp [H,atU]
  have eqP (x:σ → ℂ) : P.ev x=Repeat.Fill.Shared.adapt (replaceY (A.ev x) (atU Y x)) Z:=by
    rw [←ev_replace,←eqH x]
    rfl
  have rk (x:σ → ℂ) : (R.map (MvPolynomial.eval x)).rank =
      finrank ℂ ↥(span ℂ (Set.range (coreRows h (A.ev x) (atU Y x) Z)) ⊔
        span ℂ (Set.range (bulkRows (atU Y x) Z))) := by
    have e:=bulk_rank h P G (tailZ H) x (inj x)
    have f:atU (tailZ H) x=tailZ Z:=by rw [←eqH x];rfl
    rw [eqP,eqG,f] at e
    exact e
  obtain ⟨x,e⟩:=pt
  unfold Covers at e
  refine (Often.mat (k:=finrank ℂ (Repeat.V B.K B.l)) R ⟨x,by rw [rk,e,finrank_top]⟩).mono ?_
  intro x hx
  rw [rk] at hx
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hx)

#print axioms varying
end Open78
end
end RectangularH3.U2Jan.High77
