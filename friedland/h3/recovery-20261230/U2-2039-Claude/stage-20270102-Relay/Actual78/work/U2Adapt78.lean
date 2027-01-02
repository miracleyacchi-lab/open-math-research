import U2Adjust78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open Compact (B)
namespace Assembly
variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)
    (Q:∀ i:Fin a,C b →ₗ[ℂ] C (T.K i.val))
    (g:∀ i:Fin a,C (T.K i.val) ≃ₗ[ℂ] C (T.K i.val))

def Stable :=
  ∀ j:Fin a, let i:=next59 j
             let M:=(U j ⊓ U i).map (Q i)
             M.map (g i).toLinearMap=M

def Ready :=
  ∀ j:Fin a, let i:=next59 j
             Function.Surjective ((Q i).domRestrict (U j)) ∧ (Q i).ker=U (B j)

def Simultaneous :=
  ∃ D':Assembly T a b z U, D'.Large ∧ D'.Restore ∧ D'.S=D.S ∧
    ∀ j:Fin a,(D'.f j).W=(D.f j).W ∧ (D'.f j).E=(D.f j).E ∧
      ∀ w,Q (next59 j) ((D'.f j).φ w)=g (next59 j) (Q (next59 j) ((D.f j).φ w))

theorem adapt (lg:D.Large) (rd:Ready (T:=T) (U:=U) Q)
    (st:Stable (T:=T) (U:=U) Q g) : D.Simultaneous Q g := by
  have pick (j:Fin a) : ∃ ψ,Adjusted (U j) (U (next59 j)) (U (B j)) (D.f j).W
      (D.f j).φ ψ (Q (next59 j)) (g (next59 j)) := by
    obtain ⟨_,_,_,_,inj,ran,meet,_,_⟩:=D.sizes j
    exact adjust inj ran meet (rd j).1 (rd j).2 (st j)
  choose ψ hψ using pick
  let F (j:Fin a) : Flag54 (U (B j)) (D.S j) :=
    ⟨(D.f j).W,(D.f j).E,ψ j,(D.f j).support,fun w hw=>
      ((hψ j).kill (diagonal (weight (D.S j).s (D.S j).y) w)).trans ((D.f j).kernel w hw)⟩
  let D' : Assembly T a b z U := {
    S:=D.S
    sites:=D.sites
    f:=F
    sizes:=by
      intro j
      obtain ⟨sub,d,e,ax,_,_,_,x,y⟩:=D.sizes j
      exact ⟨sub,d,e,ax,(hψ j).inj,(hψ j).ran,(hψ j).meet,((hψ j).size _ _).trans x,
        ((hψ j).size _ _).trans y⟩ }
  refine ⟨D',?_,D'.restore,rfl,fun j=>⟨rfl,rfl,(hψ j).act⟩⟩
  intro j
  exact (lg j).trans_eq ((hψ j).rank _).symm

#print axioms adapt
end Assembly
end
end RectangularH3.U2Jan.High77
