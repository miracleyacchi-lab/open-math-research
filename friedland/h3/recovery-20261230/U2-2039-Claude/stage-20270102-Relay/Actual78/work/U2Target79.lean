import U2LiftEach79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

variable (F:Family78 (instanceTable a b t) a b)

variable (L:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K)

def imageData (s:C (site (instanceTable a b t) z i.val).P) :=
  setSpeed (front (D.S i) hp 0 (D.f i).W (W i)
    (fun l=>L (prev59 i) (preR D W i l))
    (fun l=>L (prev59 i) (preM D W i h l))) s

def imageY (j:AtPoint (instanceTable a b t) a z i.val) :=
  imageAt u Y (Pic E (D.rebase u Y) i) L ((E i).pair.right.keep j)

def Target :=
  ∃ s:C (site (instanceTable a b t) z i.val).P,∃ Z:AtPoint (instanceTable a b t) a z i.val → C (site (instanceTable a b t) z i.val).l,
    Covers h (imageData D W i h hp L s) (imageY D u Y E i L) Z

theorem brings (eq:Pic E (Glue78.place u Y F) i=Pic E (D.rebase u Y) i)
    (act:∀ j w, Pic E (D.rebase u Y) i (F j w)=L j w)
    (win:Target D u Y E W i h hp L) : Wins D u Y E W i h hp F := by
  have ey:py (Glue78.place u Y F) E i=imageY D u Y E i L:=by
    funext j
    unfold py
    rw [eq]
    exact at_label u Y F _ L act _
  obtain ⟨s,Z,g⟩:=win
  have em:Glue78.raw D u Y E W i h hp F s=imageData D W i h hp L s := by
    unfold Glue78.raw imageData
    rw [eq]
    simp only [LinearMap.comp_apply,act]
  exact ⟨s,Z,by rw [ey,em];exact g⟩

def QuotientChoices :=
  ∀ i:Fin a, ∃ (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val) (L:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K),
    Addresses u E i hp ∧ Inside D (Pic E (D.rebase u Y) i) L ∧ Target D u Y E W i h hp L

theorem brings_all (slots:SlotsOf (instanceTable a b t) a n u)
    (p:∀i:Fin a,Prescribed (T:=(instanceTable a b t)) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (ker:∀ i,LinearMap.ker (Pic E (D.rebase u Y) i)=U (killedGroup i))
    (q:QuotientChoices D u Y E W) : Glue78.Relax.Each D u Y E W := by
  intro i
  obtain ⟨h,hp,L,adr,can,w⟩:=q i
  obtain ⟨G,ok,eq,act⟩:=lift_each D _ L can (ker i)
  have pr:=kill_place D u Y G slots (E i).pair (p i) eq
  exact ⟨h,hp,G,adr,ok,brings D u Y E W i h hp G L pr act w⟩

#print axioms brings
#print axioms brings_all
end Receiver79
end
end RectangularH3.U2Jan.High77
