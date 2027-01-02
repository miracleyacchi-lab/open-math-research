import U2Moving80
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

/-- The second, speed, and third vectors can all depend on I. -/
def Individually :=
  ∀ I:Index (instanceTable a b t) a z i.val,
    ∃ (F:Family78 (instanceTable a b t) a b) (s:C (site (instanceTable a b t) z i.val).P) (Z:AtPoint (instanceTable a b t) a z i.val → C (site (instanceTable a b t) z i.val).l),
      Legal D F ∧ Passed D u Y E W i h hp F s Z I

theorem interchange :
    Individually D u Y E W i h hp ↔
      ∃ F:Family78 (instanceTable a b t) a b, Legal D F ∧ Wins D u Y E W i h hp F := by
  classical
  constructor
  · intro cases
    choose L v R ok one using cases
    have oo:=Often.all (fun I:Index (instanceTable a b t) a z i.val=>
      open_at D u Y E W i h hp L v R I I (one I))
    obtain ⟨x,t⟩:=oo.get
    refine ⟨blend L x,legal_blend D L ok x,combo v x,?_⟩
    exact (wins_iff _ _ _).mpr ⟨combo R x,t⟩
  rintro ⟨F,g,s,w⟩
  obtain ⟨Z,q⟩:=(wins_iff _ _ _).mp w
  intro I
  exact ⟨F,s,Z,g,q I⟩

def IndependentTests :=
  ∀ i:Fin a, ∃ (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val),
    Addresses u E i hp ∧ Individually D u Y E W i h hp

theorem whole_iff :
    IndependentTests D u Y E W ↔ Glue78.Relax.Each D u Y E W := by
  constructor
  · intro f j
    obtain ⟨h,hp,adr,ok⟩:=f j
    obtain ⟨F,leg,w⟩:=(interchange D u Y E W j h hp).mp ok
    exact ⟨h,hp,F,adr,leg,w⟩
  intro f j
  obtain ⟨h,hp,F,adr,leg,w⟩:=f j
  exact ⟨h,hp,adr,(interchange D u Y E W j h hp).mpr ⟨F,leg,w⟩⟩

#print axioms interchange
#print axioms whole_iff
end Pieces80
end
end RectangularH3.U2Jan.High77
