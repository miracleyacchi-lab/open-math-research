import U2Linear78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2700000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

namespace Glue78
open Assembly Global78 Open78
open Compact (B)
variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)
abbrev Family78 (T:Table) (a b:ℕ):=∀ j:Fin a,C (T.M j.val) →ₗ[ℂ] C b
variable (F:Family78 T a b)
def Can := ∀ j,Allowed (U j) (U (next59 j)) (U (B j)) (D.f j).W (D.f j).φ (F j)
def Works := ∀ j,Exact (U j) (U (next59 j)) (U (B j)) (D.f j).W (D.f j).φ (F j)

def original : Family78 T a b:=fun i=>(D.f i).φ
theorem original_ok : Can D (original D) := by
  intro i
  obtain ⟨_,_,_,_,_,r,m,_⟩:=D.sizes i
  exact ⟨fun x=>by rw [←r];exact ⟨x,rfl⟩,fun x hx=>by rw [←m];exact ⟨x,hx,rfl⟩,fun _ h=>h⟩

def again (pr:Works D F) : Assembly T a b z U where
  S:=D.S
  sites:=D.sites
  f:=fun j=>⟨(D.f j).W,(D.f j).E,F j,(D.f j).support,fun w hw=>
      ((pr j).kill (diagonal (weight (D.S j).s (D.S j).y) w)).trans ((D.f j).kernel w hw)⟩
  sizes:=by
    intro j
    obtain ⟨sub,d,e,ax,_,_,_,x,y⟩:=D.sizes j
    exact ⟨sub,d,e,ax,(pr j).inj,(pr j).ran,(pr j).meet,((pr j).size _ _).trans x,
        ((pr j).size _ _).trans y⟩

theorem large_again (pr:Works D F) (lg:D.Large) : (again D F pr).Large :=
  fun j=>(lg j).trans_eq ((pr j).rank _).symm

theorem works_of_inj (can:Can D F) (ok:∀ j,Function.Injective (F j)) : Works D F := by
  intro j
  obtain ⟨_,_,_,_,inj,r,m,_⟩:=D.sizes j
  exact exact_map (can j) inj (ok j) r m

#print axioms large_again
#print axioms works_of_inj
end Glue78
end
end RectangularH3.U2Jan.High77
