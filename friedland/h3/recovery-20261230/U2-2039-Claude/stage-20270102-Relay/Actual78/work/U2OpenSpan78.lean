import U2Spans78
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

def Covers (h:B.Ok) (A:Local ℂ B) (Y:Points B ι q → C B.K) (Z:Points B ι q → C B.l) :=
  span ℂ (Set.range (coreRows h A Y Z)) ⊔ span ℂ (Set.range (bulkRows Y Z))=⊤

theorem cover_open [Fintype ι] (h:B.Ok) (A:Local (Poly σ) B)
    (Y:Points B ι q → C B.K) (Z:Points B ι q → Fin B.l → Poly σ)
    (inj:∀ x,Function.Injective (A.ev x).M.s)
    (pt:∃ x,Covers h (A.ev x) Y (atU Z x)) :
    Often fun x=>Covers h (A.ev x) Y (atU Z x) := by
  let F:Points B ι q → Fin B.K → Poly σ:=fun i j=>MvPolynomial.C (Y i j)
  let G:=Sum.elim (spare F) (rest F)
  let P:=Repeat.Fill.Shared.adapt (replaceY A F) Z
  let R:=bulkMat h P G (tailZ Z)
  have eqF (x:σ → ℂ):atU F x=Y:=by ext; simp [atU,F]
  have eqG (x:σ → ℂ):atU G x=Sum.elim (spare Y) (rest Y):=by
    funext j
    cases j <;> exact congrFun (eqF x) _
  have eqP (x:σ → ℂ) : P.ev x=Repeat.Fill.Shared.adapt (replaceY (A.ev x) Y) (atU Z x):=by
    have f:=ev_replace A F x
    rw [eqF] at f
    rw [←f]
    rfl
  have rk (x:σ → ℂ) : (R.map (MvPolynomial.eval x)).rank =
      finrank ℂ ↥(span ℂ (Set.range (coreRows h (A.ev x) Y (atU Z x))) ⊔
        span ℂ (Set.range (bulkRows Y (atU Z x)))) := by
    have e:=bulk_rank h P G (tailZ Z) x (inj x)
    rw [eqP,eqG] at e
    exact e
  obtain ⟨x,e⟩:=pt
  unfold Covers at e
  refine (Often.mat (k:=finrank ℂ (Repeat.V B.K B.l)) R ⟨x,by rw [rk,e,finrank_top]⟩).mono ?_
  intro x hx
  rw [rk] at hx
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hx)

#print axioms cover_open
end Open78
end
end RectangularH3.U2Jan.High77
