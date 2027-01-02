import U2Lifting79
import U2Keep79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

namespace Receiver79
open Assembly Global78 Glue78 Glue78.Relax Open78
variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly T a b z U) (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (E:Nets T a b c n z) (W:D.Bases) (F:Family78 T a b)

abbrev Trial (T:Table) (a k:ℕ) := ∀ j:Fin a,C (T.M j.val) →ₗ[ℂ] C k
variable {k:ℕ} (Q:C b →ₗ[ℂ] C k) (L:Trial T a k)

def latent (j:Fin a) := (D.f j).E.map (diagonal (weight (D.S j).s (D.S j).y))

def Inside := ∀ j:Fin a,
  Feasible (D.f j).W (latent D j) (U j) (U (next59 j)) (U (Compact.B j)) Q (L j)

theorem lift_each (ok:Inside D Q L) (ker:Q.ker=U (killedGroup i)) :
    ∃ G:Family78 T a b,Legal D G ∧ G (killedGroup i)=(D.f (killedGroup i)).φ ∧
      ∀ j w,Q (G j w)=L j w := by
  have one (j:Fin a) : ∃ f:C (T.M j.val) →ₗ[ℂ] C b,
      ((∀w,f w∈U j) ∧ (∀w∈(D.f j).W,f w∈U j ⊓ U (next59 j)) ∧
      (∀ w∈(D.f j).E,f (diagonal (weight (D.S j).s (D.S j).y) w)∈U (Compact.B j))) ∧
      (j=killedGroup i→f=(D.f j).φ) ∧ ∀w,Q (f w)=L j w := by
    obtain ⟨f,u,v,h,q⟩:=(lifting _ _ _ _ _ _ _).mp (ok j)
    by_cases e:j=killedGroup i
    · subst j
      refine ⟨_,legal_original D _,fun _=>rfl,?_⟩
      intro w
      rw [←q]
      have kill (v:C b) (p:v∈U (killedGroup i)):Q v=0:=LinearMap.mem_ker.mp (ker.symm ▸ p)
      exact (kill _ ((legal_original D _).1 w)).trans (kill _ (u w)).symm
    exact ⟨f,⟨u,fun w hw=>⟨u w,v w hw⟩,fun w hw=>h _ ⟨w,hw,rfl⟩⟩,fun t=>(e t).elim,q⟩
  choose G legal eq val using one
  exact ⟨G,legal,eq _ rfl,val⟩

def imageAt (r:Fin n) :=
  Function.extend u (fun x:Idx T a=>L x.1 (Pi.single x.2 1)) (fun p=>Q (Y p)) r

theorem at_label (act:∀ j w,Q (F j w)=L j w) (r:Fin n) :
    Q (Glue78.place u Y F r)=imageAt u Y Q L r := by
  by_cases h:∃j,u j=r
  · obtain ⟨j,rfl⟩:=h
    have hx:Glue78.place u Y F (u j)=F j.1 (Pi.single j.2 1):=
      u.injective.extend_apply (fun v:Idx T a=>F v.1 (Pi.single v.2 1)) Y j
    rw [hx,act]
    exact (u.injective.extend_apply (fun x:Idx T a=>L x.1 (Pi.single x.2 1)) (fun p=>Q (Y p)) j).symm
  change Q (Function.extend u (fun v:Idx T a=>F v.1 (Pi.single v.2 1)) Y r)=imageAt u Y Q L r
  simp [imageAt,Function.extend,h]

#print axioms lift_each
#print axioms at_label
end Receiver79
end
end RectangularH3.U2Jan.High77
