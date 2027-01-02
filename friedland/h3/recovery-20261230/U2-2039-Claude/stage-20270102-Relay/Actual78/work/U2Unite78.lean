import U2PolyFrame78
import U2AgainRoutes78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Glue78
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases) (v:Fin n → ℂ)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

variable (F:Family78 (instanceTable a b t) a b)

/-- Each receiver may choose all second vectors anew, even singular ones,
subject only to the indicated linear constraints, and the speeds and third vectors. -/
def Each :=
  ∀ i:Fin a, ∃ (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val) (F:Family78 (instanceTable a b t) a b),
    Addresses u E i hp ∧ Can D F ∧ Wins D u Y E W i h hp F

theorem glue (one:Each D u Y E W) :
    ∃ (F:Family78 (instanceTable a b t) a b) (pr:Works D F), Separate (again D F pr) u (place u Y F) E W := by
  choose h hp J adr can w using one
  let L:Option (Fin a) → Family78 (instanceTable a b t) a b :=fun q=>q.elim (original D) J
  have permits (i:Option (Fin a)) :Can D (L i):=by
    cases i with
    | none => exact original_ok D
    | some j => exact can j
  have ok:=works_open D L permits none rfl
  have win (j:Fin a):Often fun x=>Wins D u Y E W j (h j) (hp j) (blend L x):=
    win_open D u Y E W j (h j) (hp j) L (some j) (w j)
  obtain ⟨y,pr,all⟩:=(ok.both (Often.all win)).get
  refine ⟨blend L y,pr,fun i=>⟨h i,hp i,adr i,?_⟩⟩
  exact can_cover D u Y E W i (h i) (hp i) (blend L y) pr (all i)

#print axioms glue
end Glue78
end
end RectangularH3.U2Jan.High77
