import U2Pieces80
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
namespace Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

variable (F:Family78 (instanceTable a b t) a b)

def TryOne (I:Index (instanceTable a b t) a z i.val) :=
  ∃ (L:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K) (s:C (site (instanceTable a b t) z i.val).P) (Z:AtPoint (instanceTable a b t) a z i.val → C (site (instanceTable a b t) z i.val).l),
    Inside D (Pic E (D.rebase u Y) i) L ∧
      testOne h (imageData D W i h hp L s) (imageY D u Y E i L) Z I

theorem at_quotient (slots:SlotsOf (instanceTable a b t) a n u)
    (p:Prescribed (T:=(instanceTable a b t)) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (ker:LinearMap.ker (Pic E (D.rebase u Y) i)=U (killedGroup i))
    (all:∀I,TryOne D u Y E W i h hp I) : Individually D u Y E W i h hp := by
  intro I
  obtain ⟨L,s,Z,ok,good⟩:=all I
  obtain ⟨G,leg,fix,act⟩:=lift_each D _ L ok ker
  have eq:Pic E (Glue78.place u Y G) i=Pic E (D.rebase u Y) i:=
    kill_place D u Y G slots (E i).pair p fix
  have ey:py (Glue78.place u Y G) E i=imageY D u Y E i L:=by
    funext j
    unfold py
    rw [eq]
    exact at_label u Y G _ L act _
  have em:Glue78.raw D u Y E W i h hp G s=imageData D W i h hp L s := by
    unfold Glue78.raw imageData
    rw [eq]
    simp only [LinearMap.comp_apply,act]
  refine ⟨G,s,Z,leg,?_⟩
  unfold Passed
  rw [ey,em]
  exact good

def QuotientTests :=
  ∀ i:Fin a, ∃ (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val),
    Addresses u E i hp ∧ ∀I,TryOne D u Y E W i h hp I

theorem from_quotient (slots:SlotsOf (instanceTable a b t) a n u)
    (p:∀i:Fin a,Prescribed (T:=(instanceTable a b t)) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (ker:∀i,LinearMap.ker (Pic E (D.rebase u Y) i)=U (killedGroup i))
    (all:QuotientTests D u Y E W) : IndependentTests D u Y E W := by
  intro i
  obtain ⟨h,hp,adr,r⟩:=all i
  exact ⟨h,hp,adr,at_quotient D u Y E W i h hp slots (p i) (ker i) r⟩

theorem of_old (rk:Receiver79.QuotientChoices D u Y E W) : QuotientTests D u Y E W := by
  intro i
  obtain ⟨h,hp,L,adr,ok,s,Z,g⟩:=rk i
  refine ⟨h,hp,adr,?_⟩
  obtain ⟨R,r⟩:=(wins_iff h (imageData D W i h hp L s) (imageY D u Y E i L)).mp ⟨Z,g⟩
  intro I
  exact ⟨L,s,R,ok,r I⟩

#print axioms at_quotient
#print axioms from_quotient
#print axioms of_old
end Pieces80
end
end RectangularH3.U2Jan.High77
