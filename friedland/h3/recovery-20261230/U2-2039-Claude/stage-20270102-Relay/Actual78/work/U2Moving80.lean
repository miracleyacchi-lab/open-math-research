import U2Test80
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 4500000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

variable (F:Family78 (instanceTable a b t) a b)

abbrev Index (T:Table) (a z i:ℕ) := Finset (Spare T a z i ⊕ Fin (flexible T a z i))

def Passed (s:C (site (instanceTable a b t) z i.val).P) (Z:AtPoint (instanceTable a b t) a z i.val → C (site (instanceTable a b t) z i.val).l) (I:Index (instanceTable a b t) a z i.val) :=
  testOne h (Glue78.raw D u Y E W i h hp F s) (py (Glue78.place u Y F) E i) Z I

variable [Fintype σ] (L:σ → Family78 (instanceTable a b t) a b)
    (v:σ → C (site (instanceTable a b t) z i.val).P) (R:σ → AtPoint (instanceTable a b t) a z i.val → C (site (instanceTable a b t) z i.val).l)

def movingFrame :=
  setSpeed (familyPoly D u Y E W i h hp L 0) (fun j=>polynomial (fun r=>v r j))

theorem frame_at (x:σ → ℂ) :
    (movingFrame D u Y E W i h hp L v).ev x=Glue78.raw D u Y E W i h hp (blend L x) (combo v x) := by
  have value:(fun j=>MvPolynomial.eval x (polynomial (fun r=>v r j)))=combo v x:=by
    funext j
    rw [Glue78.evaluate]
    simp only [combo,Finset.sum_apply,Pi.smul_apply]
  change setSpeed ((familyPoly D u Y E W i h hp L 0).ev x)
    (fun j=>MvPolynomial.eval x (polynomial (fun r=>v r j)))=_
  rw [value,family_eval]
  rfl

theorem open_at [DecidableEq σ] (r:σ) (I:Index (instanceTable a b t) a z i.val)
    (one:Passed D u Y E W i h hp (L r) (v r) (R r) I) :
    Often fun x=>Passed D u Y E W i h hp (blend L x) (combo v x) (combo R x) I := by
  let A:=movingFrame D u Y E W i h hp L v
  let P:=keepPoly u Y E i L
  let H:AtPoint (instanceTable a b t) a z i.val → Fin (site (instanceTable a b t) z i.val).l → Poly σ := fun j k=>polynomial (fun r=>R r j k)
  have eh (x:σ → ℂ):atU H x=combo R x:=by
    funext j k
    change MvPolynomial.eval x (polynomial (fun r=>R r j k))=combo R x j k
    rw [Glue78.evaluate]
    simp only [combo,Finset.sum_apply,Pi.smul_apply]
  have inj (x:σ → ℂ) : Function.Injective (A.ev x).M.s:=by
    unfold A
    rw [frame_at]
    apply slope_subset
    have e:(D.S i).p=(site (instanceTable a b t) z i.val).p:=(D.sites i).1
    have flag:=h.flag
    unfold Site.P
    omega
  have pt:∃ x,testOne h (A.ev x) (atU P x) (atU H x) I:=by
    refine ⟨Pi.single r 1,?_⟩
    unfold A P
    rw [frame_at,y_eval,eh,peak,corner,corner]
    exact one
  refine (test_open h A P H inj I pt).mono ?_
  intro x hx
  unfold A P at hx
  rw [frame_at,y_eval,eh] at hx
  exact hx

#print axioms frame_at
#print axioms open_at
end Pieces80
end
end RectangularH3.U2Jan.High77
