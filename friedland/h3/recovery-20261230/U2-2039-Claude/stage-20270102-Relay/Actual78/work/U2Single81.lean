import U2Shift81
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
namespace Flex81
open Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Q:C b →ₗ[ℂ] C k) (L H:Trial T a k)
theorem shift_eq (x:Idx T a) :
    imageAt u Y Q L (u x)=L x.1 (Pi.single x.2 1):=
  u.injective.extend_apply (fun g:Idx T a=>L g.1 (Pi.single g.2 1)) (fun p=>Q (Y p)) x

theorem shift_ne (x:Idx T a)
    (eq:∀ g:Idx T a,g≠x → H g.1 (Pi.single g.2 1)=L g.1 (Pi.single g.2 1))
    (p:Fin n) (ne:p≠u x) :
    imageAt u Y Q H p=imageAt u Y Q L p := by
  by_cases h:∃ g,u g=p
  · obtain ⟨g,rfl⟩:=h
    rw [shift_eq,shift_eq,eq g (fun t=>ne (congrArg u t))]
  simp [imageAt,Function.extend,h]

variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)
theorem at_one (ok:Inside D Q L) (full:∀j:Fin a,j≠killedGroup i→(U j).map Q=⊤)
    (p0:Fin n) (x:Idx T a) (adr:p0=u x)
    (good:x.1≠killedGroup i) (off:p T z x.1.val≤x.2.val) (y:C k) :
    ∃ H:Trial T a k,Inside D Q H ∧
      (∀ g,∀ v:C (T.M g.val),Supp (p T z g.val) v → H g v=L g v) ∧
      imageAt u Y Q H p0=y ∧
      ∀ p:Fin n,p≠p0 → imageAt u Y Q H p=imageAt u Y Q L p := by
  obtain ⟨R,a,b,c,d⟩:=shift D Q L ok x.1 x.2 off (full _ good) y
  subst p0
  exact ⟨R,a,b,(shift_eq u Y Q R x).trans c,shift_ne u Y Q L R x d⟩

#print axioms at_one

end Flex81
end
end RectangularH3.U2Jan.High77

