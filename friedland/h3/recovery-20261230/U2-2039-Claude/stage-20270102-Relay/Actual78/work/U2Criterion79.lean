import U2Tail79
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


def LocalRank :=
  ∃ s:C (site (instanceTable a b t) z i.val).P,
    RankTest h (imageData D W i h hp L s) (imageY D u Y E i L)

theorem target_iff : Target D u Y E W i h hp L ↔ LocalRank D u Y E W i h hp L := by
  unfold Target LocalRank
  exact exists_congr fun _=>(rank_iff _ _ _).symm

def RankChoices :=
  ∀ i:Fin a, ∃ (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val) (L:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K),
    Addresses u E i hp ∧ Inside D (Pic E (D.rebase u Y) i) L ∧ LocalRank D u Y E W i h hp L


theorem by_rank : QuotientChoices D u Y E W ↔ RankChoices D u Y E W := by
  simp only [QuotientChoices,RankChoices,target_iff]

theorem realize_by_rank
    (V:Data n b c ℂ) (x:Coord → ℂ)
    (D:Assembly (instanceTable a b t) a b z (blocks u V.A)) (W:D.Bases)
    (ha:3≤a) (test:ChecksRep (instanceTable a b t) a z) (reg:Regular V.A)
    (slots:SlotsOf (instanceTable a b t) a n u) (lg:D.Large) (eq:Y=D.rebase u V.A)
    (cs:Charts78 u V x Y E) (run:D.Routed u Y E W)
    (rk:RankChoices D u V.A E W) : Glue78.Relax.Realized u V x D E W := by
  have p (i:Fin a) : Prescribed (T:=instanceTable a b t) (a:=a) (z:=z) (i:=i.val) (E i).pair:=by
    obtain ⟨_,lay,_⟩:=cs i
    exact lay.1
  have ker (i:Fin a) : LinearMap.ker (Pic E (D.rebase u V.A) i)=blocks u V.A (killedGroup i):=by
    rw [←eq]
    obtain ⟨_,_,_,_,k⟩:=cs i
    exact k
  exact Glue78.Relax.simultaneous78 u V x D Y E W ha test reg slots lg eq cs run
    (brings_all D u V.A E W slots p ker ((by_rank D u V.A E W).mpr rk))

#print axioms target_iff
#print axioms by_rank
#print axioms realize_by_rank
end Receiver79
end
end RectangularH3.U2Jan.High77
