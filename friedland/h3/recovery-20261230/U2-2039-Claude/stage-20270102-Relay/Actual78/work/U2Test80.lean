import U2Criterion79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable {σ ι:Type} {q:ℕ} {B:Site} [Fintype ι] [DecidableEq ι]
open Finset

def testOne (h:B.Ok) (A:Local ℂ B) (Y:Points B ι q → C B.K) (Z:Points B ι q → C B.l)
    (I:Finset (ι ⊕ Fin q)) :=
  finrank ℂ (Repeat.V B.K B.l) ≤
    extended h (Repeat.Fill.Shared.adapt (replaceY A Y) Z) (Sum.elim (spare Y) (rest Y)) I + Iᶜ.card

theorem wins_iff (h:B.Ok) (A:Local ℂ B) (Y:Points B ι q → C B.K) :
    (∃Z,Covers h A Y Z) ↔ ∃Z,∀ I,testOne h A Y Z I := by
  rw [←rank_iff]
  constructor
  · rintro ⟨a,b,c,p⟩
    exact ⟨Sum.elim a (Sum.elim b (Sum.elim c 0)),p⟩
  rintro ⟨Z,t⟩
  exact ⟨fun j=>Z (.inl j),fun j=>Z (.inr (.inl j)),fun j=>Z (.inr (.inr (.inl j))),t⟩

theorem test_open (h:B.Ok) (A:Local (Poly σ) B)
    (Y:Points B ι q → Fin B.K → Poly σ) (Z:Points B ι q → Fin B.l → Poly σ)
    (inj:∀ x,Function.Injective (A.ev x).M.s) (I:Finset (ι ⊕ Fin q))
    (pt:∃ x,testOne h (A.ev x) (atU Y x) (atU Z x) I) :
    Often fun x=>testOne h (A.ev x) (atU Y x) (atU Z x) I := by
  let G:=Sum.elim (spare Y) (rest Y)
  let P:=Repeat.Fill.Shared.adapt (replaceY A Y) Z
  let R:=extraMat h P G I
  have eqG (x:σ → ℂ):atU G x=Sum.elim (spare (atU Y x)) (rest (atU Y x)):=by
    funext j;cases j <;> rfl
  have eqP (x:σ → ℂ) : P.ev x=Repeat.Fill.Shared.adapt (replaceY (A.ev x) (atU Y x)) (atU Z x):=by
    rw [←ev_replace]
    rfl
  have rk (x:σ → ℂ) : (R.map (MvPolynomial.eval x)).rank =
      extended h (Repeat.Fill.Shared.adapt (replaceY (A.ev x) (atU Y x)) (atU Z x))
        (Sum.elim (spare (atU Y x)) (rest (atU Y x))) I := by
    have e:=extra_rank h P G I x (inj x)
    rw [eqP,eqG] at e
    exact e
  let n:=finrank ℂ (Repeat.V B.K B.l)
  obtain ⟨x,hx⟩:=pt
  have op:=Often.mat (k:=n-Iᶜ.card) R ⟨x,by rw [rk];exact Nat.sub_le_iff_le_add.mpr hx⟩
  refine op.mono ?_
  intro y hy
  rw [rk] at hy
  exact Nat.sub_le_iff_le_add.mp hy

#print axioms wins_iff
#print axioms test_open
end Pieces80
end
end RectangularH3.U2Jan.High77
