import U2Basis78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 850000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

theorem pair_basis {m k d r:ℕ} {W E:Submodule ℂ (C m)} {X Y:C m →ₗ[ℂ] C k}
    (hr:r<d) (sz:finrank ℂ ↥W=d) (hx:Function.Injective (X.domRestrict W))
    (hy:r≠0 → finrank ℂ ↥(W.map Y)=r) (hy0:∀w∈W,Y w=0 ↔ w∈E) :
    ∃ w:Basis (Fin d) ℂ ↥W, LinearIndependent ℂ (fun l=>X (w l)) ∧
      (∀ l:Fin d, l.val<d-r → r≠0 → (w l).val∈E) ∧
      ∀ h:r≤d, LinearIndependent ℂ (fun l:Fin r=>Y (w (lastIndex h l))) := by
  have full (w:Basis (Fin d) ℂ ↥W) : LinearIndependent ℂ (fun l=>X (w l)) :=
    w.linearIndependent.map' (X.domRestrict W) (LinearMap.ker_eq_bot.mpr hx)
  by_cases z:r=0
  · subst r
    let w:=finBasisOfFinrankEq ℂ ↥W sz
    exact ⟨w,full w,fun _ _ h=>(h rfl).elim,fun _=>linearIndependent_empty_type⟩
  have rank:finrank ℂ ↥(Y.domRestrict W).range=r := by
    rw [LinearMap.range_domRestrict,hy z]
  obtain ⟨w,a,b⟩:=ordered_basis (Y.domRestrict W) sz rank hr.le
  exact ⟨w,full w,fun l h _ => (hy0 _ (w l).property).mp (a l h),fun _=>b⟩

namespace Assembly
variable {U:Fin a → Submodule ℂ (C b)} {k:ℕ}
variable (D:Assembly T a b z U) (j:Fin a) (Q:C b →ₗ[ℂ] C k)
abbrev Family := Basis (Fin (T.d j.val)) ℂ ↥(D.f j).W

def Ordered (w:D.Family j) :=
    LinearIndependent ℂ (fun l=> D.common j Q (w l)) ∧
    (∀ l:Fin (T.d j.val), l.val<T.d j.val-CentralPlan.r T z j.val →
      CentralPlan.e T z j.val=1 → (w l).val∈(D.f j).E) ∧
    ∀ hr:CentralPlan.r T z j.val≤T.d j.val, LinearIndependent ℂ
      (fun l:Fin (CentralPlan.r T z j.val) => D.special j Q (w (lastIndex hr l)))

theorem order {u:Idx T a ↪ Fin n} {Y:Matrix (Fin n) (Fin b) ℂ}
    (im:D.Images u Y j Q) (hr:CentralPlan.r T z j.val<T.d j.val) :
    ∃ w:D.Family j, D.Ordered j Q w := by
  obtain ⟨w,f,g,k⟩:=pair_basis hr (D.sizes j).2.1 im.inj
    (fun h=>im.starRank (by simp [CentralPlan.e,h])) im.starKer
  refine ⟨w,f,fun l h e=>g l h ?_,k⟩
  intro zero
  simp [CentralPlan.e,zero] at e
end Assembly
#print axioms Assembly.order
end
end RectangularH3.U2Jan.High77
