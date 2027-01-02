import U2Single81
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


variable (H:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K)

theorem constant_image
    (fix:∀ g,∀ v:C ((instanceTable a b t).M g.val),Supp (p (instanceTable a b t) z g.val) v → H g v=L g v)
    (s:C (site (instanceTable a b t) z i.val).P) :
    imageData D W i h hp H s=imageData D W i h hp L s := by
  let j:=prev59 i
  have hw (w:↥(D.f j).W) (v:Fin ((instanceTable a b t).M j.val))
      (hv:p (instanceTable a b t) z j.val≤v.val):w.val v=0:=by
    rw [←(D.sites j).1] at hv
    exact (D.f j).support _ w.2 _ hv
  have h1 (l:Fin ((site (instanceTable a b t) z i.val).d+1)) :
      H j (preR D W i l)=L j (preR D W i l):=by
    apply fix
    intro v hv
    unfold preR
    split
    · rename_i e
      have g:=hw (W j ⟨l.val,e⟩) v hv
      change (-commonPre D W i ⟨l.val,e⟩) v=0
      dsimp [commonPre,diagonal]
      exact neg_eq_zero.mpr (mul_eq_zero_of_right _ g)
    rfl
  have h2 (l:Demand (site (instanceTable a b t) z i.val).q (site (instanceTable a b t) z i.val).f (site (instanceTable a b t) z i.val).b) :
      H j (preM D W i h l)=L j (preM D W i h l):=by
    apply fix
    intro v hv
    rcases l with l|⟨f,l⟩
    · rfl
    cases l using Fin.cases with
    | zero=>rfl
    | succ k=>
      have g:=hw (W j (lastIndex h.extra.le k)) v hv
      change (-lastPre D W i h k) v=0
      dsimp [lastPre,diagonal]
      exact neg_eq_zero.mpr (mul_eq_zero_of_right _ g)
  unfold imageData
  rw [show (fun l=>H (prev59 i) (preR D W i l))=(fun l=>L (prev59 i) (preR D W i l)) from funext h1,
      show (fun l=>H (prev59 i) (preM D W i h l))=(fun l=>L (prev59 i) (preM D W i h l)) from funext h2]

#print axioms constant_image

end Flex81
end
end RectangularH3.U2Jan.High77

