import U2Reform78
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
theorem renewed_routes (pr:Admissible D F) (ha:3≤a) (test:ChecksRep T a z)
    (run:D.Routed u Y E W)
    (Y0:Matrix (Fin n) (Fin b) ℂ)
    (ker:∀ i,LinearMap.ker (Pic E ((renewed D F pr).rebase u Y0) i)=U (killedGroup i)) :
    (renewed D F pr).Routed u ((renewed D F pr).rebase u Y0) E W := by
  let A:=renewed D F pr
  intro i
  let j:=prev59 i
  let Q:=Pic E (A.rebase u Y0) i
  have hr:CentralPlan.r T z j.val<T.d j.val :=
    Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0<2) (test _ j.isLt).1)
  have im:A.Images u (A.rebase u Y0) j Q := by
    apply A.images _ _ _ _ _ hr
    unfold Q A j
    rw [ker,prev_target ha]
  obtain ⟨old,ord⟩:=run i
  refine ⟨im,?_,ord.2.1,?_⟩
  · exact (W j).linearIndependent.map' ((A.common j Q).domRestrict (D.f j).W)
      (LinearMap.ker_eq_bot.mpr im.inj)
  intro r
  refine li_transfer (D.special j (Pic E Y i)) (A.special j Q) (D.f j).W ?_
    (fun x=>W j (lastIndex r x)) (ord.2.2 r)
  intro w hw e
  exact (old.starKer w hw).mpr ((im.starKer w hw).mp e)

#print axioms renewed_routes
end Relax
end Glue78
end
end RectangularH3.U2Jan.High77
