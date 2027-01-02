import U2Insert81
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

variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)



variable (L:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K)


theorem quota (fl:D.Flexible)
    (full:∀j:Fin a,j≠killedGroup i→(U j).map (Pic E (D.rebase u Y) i)=⊤)
    (I:Index (instanceTable a b t) a z i.val)
    (poss:Available u E i I) : TryOne D u Y E W i h hp I := by
  obtain ⟨r,e,w,J,cap,ok,index⟩:=poss
  let T:=instanceTable a b t
  let Q:=Pic E (D.rebase u Y) i
  let t0:=Function.extend w (fun k=>eu (e k)) (0:Idx T a → C (T.K i.val))
  let y:=fun j:Fin a=>fun k:↥(J j)=>t0 ⟨j,k.val⟩
  obtain ⟨F,g,_,_,eq⟩:=modify D Q fl i full J ok y (original D) (legal_original D)
  let R:Trial T a (T.K i.val):=fun j=>Q.comp (F j)
  have can:Inside D Q R:=by
    intro j
    refine (lifting _ _ _ _ _ _ _).mpr ⟨F j,(g j).1,fun v hv=>((g j).2.1 _ hv).2,?_,fun _=>rfl⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (g j).2.2 _ hv
  refine ⟨R,0,0,can,many _ _ _ _ _ e cap ?_⟩
  intro k
  obtain ⟨h0,j,hj,q⟩:=index k
  refine ⟨j,hj,?_⟩
  have ev:Sum.elim (spare (imageY D u Y E i R)) (rest (imageY D u Y E i R)) j=
      imageAt u Y Q R (labelAt E i j):=by cases j <;> rfl
  rw [ev,q,shift_eq]
  exact (eq (w k).1 ⟨(w k).2,h0⟩).trans (w.injective.extend_apply (fun k=>eu (e k)) _ k)

#print axioms quota

end Flex81
end
end RectangularH3.U2Jan.High77

