import U2Origin81
import U2Fill81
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


def width (T:Table) (z j:ℕ) :=
  CentralRep.extra (T.K j) (T.l j) (p T z j) (T.d j+1)

def Tight (T:Table) (a z j:ℕ) :=
  delta T z j < (a-3)*T.K j

def Slim (I:Index (instanceTable a b t) a z i.val) :=
  Critical u E i I ∧
    (Tight (instanceTable a b t) a z i.val →
     FullWith D u Y E W i h hp (width (instanceTable a b t) z i.val) →
     Previous u E i I)

theorem previous_iff (slots:SlotsOf (instanceTable a b t) a n u)
    (pr:Prescribed (T:=(instanceTable a b t)) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (full:∀j:Fin a,j≠killedGroup i→(U j).map (Pic E (D.rebase u Y) i)=⊤)
    (fl:D.Flexible) (adr:Addresses u E i hp)
    (test:ChecksRep (instanceTable a b t) a z) :
    (∀I,TryOne D u Y E W i h hp I) ↔
    (∀I,Slim D u Y E W i h hp I → TryOne D u Y E W i h hp I) := by
  refine ⟨fun r I _=>r I,?_⟩
  intro r
  apply (critical_iff D u Y E W i h hp slots pr full fl adr).mpr
  intro I co
  by_cases goal:Slim D u Y E W i h hp I
  · exact r I goal
  have neg:¬(Tight (instanceTable a b t) a z i.val →
     FullWith D u Y E W i h hp (width (instanceTable a b t) z i.val) →
     Previous u E i I):=fun yes=>goal ⟨co,yes⟩
  push Not at neg
  obtain ⟨tight,hit,no⟩:=neg
  have avail:=(widths test i).resolve_left (not_le.mpr tight)
  obtain ⟨g,gi,gj,gk,mem⟩:=ordinary u E i slots pr I co.1 no
  have dense:=co.2.1 g gi gj gk mem
  have room:=avail.2.2 g
  exact extend_group D u Y E W i h hp adr fl full I g gi gj gk room
    ((room.trans dense.le).trans (Finset.card_filter_le _ _)) hit

theorem at_tight (slots:SlotsOf (instanceTable a b t) a n u)
    (pr:Prescribed (T:=(instanceTable a b t)) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (full:∀j:Fin a,j≠killedGroup i→(U j).map (Pic E (D.rebase u Y) i)=⊤)
    (fl:D.Flexible) (adr:Addresses u E i hp)
    (test:ChecksRep (instanceTable a b t) a z)
    (tight:Tight (instanceTable a b t) a z i.val)
    (hit:FullWith D u Y E W i h hp (width (instanceTable a b t) z i.val)) :
    (∀I,TryOne D u Y E W i h hp I) ↔
    (∀I,Critical u E i I → Previous u E i I → TryOne D u Y E W i h hp I) :=
  ⟨fun r I _ _=>r I,fun r=>(previous_iff D u Y E W i h hp slots pr full fl adr test).mpr
    (fun I s=>r I s.1 (s.2 tight hit))⟩

#print axioms previous_iff
#print axioms at_tight

end Flex81
end
end RectangularH3.U2Jan.High77

