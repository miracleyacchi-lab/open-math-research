import U2Available80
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

def Remaining :=
  ∀ I:Index (instanceTable a b t) a z i.val, ¬Available u E i I →
    ∃ (F:Family78 (instanceTable a b t) a b) (s:C (site (instanceTable a b t) z i.val).P) (Z:AtPoint (instanceTable a b t) a z i.val → C (site (instanceTable a b t) z i.val).l),
      Legal D F ∧ Passed D u Y E W i h hp F s Z I

def Reduced :=
  ∀ i:Fin a, ∃ (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val),
    Addresses u E i hp ∧ Remaining D u Y E W i h hp

section
variable (V:Data n b c ℂ) (D:Assembly (instanceTable a b t) a b z (blocks u V.A)) (W:D.Bases)

theorem already (free:Free u V D Y E)
    (I:Index (instanceTable a b t) a z i.val) (poss:Available u E i I) :
    ∃ F:Family78 (instanceTable a b t) a b, Legal D F ∧
      ∀s Z,Passed D u V.A E W i h hp F s Z I := by
  obtain ⟨G,r,e,leg,cap,seen⟩:=assign u E i V D Y free I poss
  exact ⟨G,leg,fun _ _=>many _ _ _ _ _ e cap seen⟩

theorem reduce_one (free:Free u V D Y E) :
    Remaining D u V.A E W i h hp ↔ Individually D u V.A E W i h hp := by
  constructor
  · intro rest I
    by_cases g:Available u E i I
    · obtain ⟨G,legal,p⟩:=already u Y E i h hp V D W free I g
      exact ⟨G,0,0,legal,p _ _⟩
    exact rest I g
  exact fun all I _=>all I

theorem exact_reduction (free:Free u V D Y E) :
    Reduced D u V.A E W ↔ Glue78.Relax.Each D u V.A E W := by
  rw [←whole_iff]
  simp only [Reduced,IndependentTests,reduce_one u Y E _ _ _ V D W free]

theorem conclude (x:Coord → ℂ)
    (ha:3≤a) (test:ChecksRep (instanceTable a b t) a z) (reg:Regular V.A)
    (slots:SlotsOf (instanceTable a b t) a n u) (lg:D.Large) (eq:Y=D.rebase u V.A)
    (cs:Charts78 u V x Y E) (run:D.Routed u Y E W) (fl:D.Flexible)
    (rk:Reduced D u V.A E W) : Glue78.Relax.Realized u V x D E W := by
  have free:=prescribe u V x D Y E test reg slots eq cs fl
  exact Glue78.Relax.simultaneous78 u V x D Y E W ha test reg slots lg eq cs run
    ((exact_reduction u Y E V D W free).mp rk)

end
#print axioms already
#print axioms reduce_one
#print axioms exact_reduction
#print axioms conclude
end Pieces80
end
end RectangularH3.U2Jan.High77
