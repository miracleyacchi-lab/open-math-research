import U2Target79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3900000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open Assembly
def ReceiverResult79 (a b c t n z:ℕ) : Prop :=
  ∃ (V:Data n b c ℂ) (x:Coord → ℂ) (u:Idx (instanceTable a b t) a ↪ Fin n)
    (D:Assembly (instanceTable a b t) a b z (blocks u V.A)) (Y:Matrix (Fin n) (Fin b) ℂ)
    (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases),
    Regular V.A ∧ Regular V.Z ∧ Function.Injective V.s ∧ SlotsOf (instanceTable a b t) a n u ∧
    (∀ i,(D.S i).s=readGroup u V.s i) ∧
    (∀ i j,(D.S i).x=(D.S j).x ∧ (D.S i).y=(D.S j).y) ∧
    D.Restore ∧ D.Large ∧ Applied a z (instanceTable a b t) V x ∧
    Y=D.rebase u V.A ∧ blocks u Y=blocks u V.A ∧
    (∀ i w, weighted u Y i w=(D.f i).φ w) ∧
    (∀ i w, w∈(D.f i).W ↔ weighted u Y i w∈blocks u Y (next59 i)) ∧
    Transfer u D V Y x ∧ Charts78 u V x Y E ∧ D.Routed u Y E W ∧
    (∀ i,At78 u V D Y E W i) ∧ (∀ i,FreeIncoming u V D Y E i) ∧
    Permitted u V x D Y E ∧
    (∃ (τ:Unit → ℂ) (η:ℂ), (∀ i,Function.Injective ((D.S i).vary τ)) ∧ η≠0 ∧
      finrank ℂ ↥(Global78.firstSpan D u Y V.Z E W V.v) ≤
      finrank ℂ ↥(Global78.actualSpan D u Y V.Z E W V.v τ η)) ∧
    (Receiver79.QuotientChoices D u V.A E W → Glue78.Relax.Realized u V x D E W)

theorem receiverResult79 (lo:5≤a) (hi:a≤8) (test:ChecksRep (instanceTable a b t) a z)
    (r:Reachable78 a b c t n z) : ReceiverResult79 a b c t n z := by
  have ha:3≤a:=by omega
  obtain ⟨V,x,u,D,Y,E,W,reg,rz,inj,slots,ss,eq,re,lg,ap,e1,e2,we,a0,tr,cs,run,at0,free⟩:=r
  refine ⟨V,x,u,D,Y,E,W,reg,rz,inj,slots,ss,eq,re,lg,ap,e1,e2,we,a0,tr,cs,run,at0,free,
    permitted u V x D Y E lo hi test reg slots ss lg ap e1 cs,
    Global78.rank_recovery D u Y V.Z E W V.v ha run,
    ?_⟩
  intro choices
  have p (i:Fin a) : Prescribed (T:=instanceTable a b t) (a:=a) (z:=z) (i:=i.val) (E i).pair:=by
    obtain ⟨_,lay,_⟩:=cs i
    exact lay.1
  have ker (i:Fin a) : LinearMap.ker (Pic E (D.rebase u V.A) i)=blocks u V.A (killedGroup i):=by
    rw [←e1]
    obtain ⟨_,_,_,_,k⟩:=cs i
    exact k
  exact Glue78.Relax.simultaneous78 u V x D Y E W ha test reg slots lg e1 cs run
    (Receiver79.brings_all D u V.A E W slots p ker choices)

def AtReceivers79 (a b t:ℕ) :=
  let c:=a+b-2+t
  let n:=expected a b c
  ∃ z,z≤120 ∧ z%15=0 ∧ ChecksRep (instanceTable a b t) a z ∧ LocalGate.High86 (instanceTable a b t) a z ∧ ReceiverResult79 a b c t n z

theorem atReceivers79 (co:Core a b t) (edge:¬Edge a b t) (frac:43*b<100*t) : AtReceivers79 a b t := by
  obtain ⟨z,small,mult,test,h,g⟩:=band78 co edge frac
  exact ⟨z,small,mult,test,h,receiverResult79 co.1 co.2.1 test g⟩

theorem atReceivers8 : AtReceivers79 8 20000 13337 := by
  obtain ⟨co,e,_,h⟩:=Boundary.high_nonempty
  exact atReceivers79 co e h.1

#print axioms receiverResult79
#print axioms atReceivers79
#print axioms atReceivers8
end
end RectangularH3.U2Jan.High77


