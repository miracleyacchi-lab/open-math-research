import U2Weaker78
import U2RankOpen78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

namespace Glue78
open Assembly Global78 Open78
open Compact (B)
variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)
variable (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (E:Nets T a b c n z) (W:D.Bases)
    (F:Family78 T a b) {σ:Type}

namespace Relax

def Both (j:Fin a) :=
  ((D.f j).W.map (diagonal (weight (D.S j).s (D.S j).x))) ⊔
    ((D.f j).W.map (diagonal (weight (D.S j).s (D.S j).y)))

def Preserves (j:Fin a) (P:Submodule ℂ (C (T.M j.val))) :=
  rankAt (U (B j)) (P.map (D.f j).φ)≤rankAt (U (B j)) (P.map (F j))

def Admissible :=
  Legal D F ∧ ∀ j:Fin a,Function.Injective (F j) ∧
    Preserves D F j ((D.f j).W.map (diagonal (weight (D.S j).s (D.S j).x))) ∧
    Preserves D F j ((D.f j).W.map (diagonal (weight (D.S j).s (D.S j).y))) ∧
    Preserves D F j (Both D j)

theorem open_inputs [Fintype σ] [DecidableEq σ] (L:σ → Family78 T a b)
    (can:∀i,Legal D (L i)) (r:σ) (hr:L r=original D) :
    Often fun x=>Admissible D (blend L x):=by
  have op (j:Fin a) (P:Submodule ℂ (C (T.M j.val))) :
      Often fun x=>Preserves D (blend L x) j P:=by
    have e:=rank_open (fun l=>L l j) r (U (B j)) P
    rw [hr] at e
    exact e
  have ip (j:Fin a) : Often fun x=>Function.Injective (blend L x j):=by
    apply injective_open (fun i=>L i j) r
    rw [hr]
    exact (D.sizes j).2.2.2.2.1
  refine Often.mono (Often.all fun j=>(ip j).both ((op j ((D.f j).W.map
    (diagonal (weight (D.S j).s (D.S j).x)))).both
    ((op j ((D.f j).W.map (diagonal (weight (D.S j).s (D.S j).y)))).both
    (op j (Both D j))))) ?_
  exact fun x h=>⟨legal_blend D L can x,h⟩

#print axioms open_inputs
end Relax
end Glue78
end
end RectangularH3.U2Jan.High77
