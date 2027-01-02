import U2Mix78
import U2Again78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2800000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

namespace Glue78
open Assembly Global78 Open78
open Compact (B)
variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)
variable (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (E:Nets T a b c n z) (W:D.Bases)
    (F:Family78 T a b) {σ:Type}

def place := Matrix.of (Function.extend u
  (fun q:Idx T a=>F q.1 (Pi.single q.2 1)) Y)

variable [Fintype σ] (L:σ → Family78 T a b)
def blend (x:σ → ℂ) : Family78 T a b := fun j=>combo (fun i=>L i j) x

theorem blend_value (x:σ → ℂ) (j:Fin a) (w:C (T.M j.val)) :
    blend L x j w=∑ r,x r • L r j w := by
  simp only [blend,combo,LinearMap.sum_apply,LinearMap.smul_apply]

theorem allowed_blend (h:∀r,Can D (L r)) (x:σ → ℂ) : Can D (blend L x) := by
  intro j
  refine ⟨fun w=>?_,fun w hw=>?_,fun w hw=>?_⟩ <;> rw [blend_value]
  · exact (U j).sum_mem fun r _=>(U j).smul_mem _ ((h r j).1 w)
  · exact (U j ⊓ U (next59 j)).sum_mem fun r _=>
      (U j ⊓ U (next59 j)).smul_mem _ ((h r j).2.1 w hw)
  exact (U (B j)).sum_mem fun r _=>(U (B j)).smul_mem _ ((h r j).2.2 w hw)

theorem works_open [DecidableEq σ] (h:∀r,Can D (L r)) (r:σ) (hr:L r=original D) :
    Often fun x=>Works D (blend L x) := by
  have op (j:Fin a):Often fun x=>Function.Injective (blend L x j) := by
    apply injective_open (fun i=>L i j) r
    rw [hr]
    exact (D.sizes j).2.2.2.2.1
  exact (Often.all op).mono fun x e=>works_of_inj D _ (allowed_blend D L h x) e

theorem peak [DecidableEq σ] (i:σ) : blend L (Pi.single i 1)=L i :=
  funext fun j=>corner (fun r=>L r j) i

def imagePoly (j:Fin a) (w:C (T.M j.val)) : Fin b → Poly σ :=
  fun k=>polynomial fun r=>L r j w k

theorem eval_poly (x:σ → ℂ) (j:Fin a) (w:C (T.M j.val)) (k:Fin b) :
    MvPolynomial.eval x (imagePoly L j w k)=blend L x j w k := by
  simp [imagePoly,evaluate,combo,blend_value,Finset.sum_apply]

def chartPoly : Matrix (Fin n) (Fin b) (Poly σ) :=
  Matrix.of (Function.extend u (fun q:Idx T a=>imagePoly L q.1 (Pi.single q.2 1))
    (fun j k=>MvPolynomial.C (Y j k)))

theorem chart_eval (x:σ → ℂ) :
    Interpolate.val x (chartPoly u Y L)=place u Y (blend L x) := by
  ext j k
  by_cases h:∃q,u q=j
  · obtain ⟨q,rfl⟩:=h
    simp only [Interpolate.val,chartPoly,place,Matrix.map_apply,Matrix.of_apply,
      u.injective.extend_apply,eval_poly]
    exact congrFun (u.injective.extend_apply (fun d:Idx T a=>blend L x d.1 (Pi.single d.2 1)) Y q).symm k
  simp [Interpolate.val,chartPoly,place,Function.extend,h]

#print axioms works_open
#print axioms chart_eval
end Glue78
end
end RectangularH3.U2Jan.High77
