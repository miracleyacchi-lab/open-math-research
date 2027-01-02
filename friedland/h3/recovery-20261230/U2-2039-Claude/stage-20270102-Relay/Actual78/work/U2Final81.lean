import U2Tests81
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
def UniformResult81 (a b c t n z:ℕ) : Prop :=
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
    D.Flexible ∧ Receiver79.Free u V D Y E ∧
    Permitted u V x D Y E ∧
    (∃ (τ:Unit → ℂ) (η:ℂ), (∀ i,Function.Injective ((D.S i).vary τ)) ∧ η≠0 ∧
      finrank ℂ ↥(Global78.firstSpan D u Y V.Z E W V.v) ≤
      finrank ℂ ↥(Global78.actualSpan D u Y V.Z E W V.v τ η)) ∧
    (Pieces80.QuotientTests D u V.A E W ↔ Flex81.Tests D u V.A E W) ∧
    (Flex81.Tests D u V.A E W → Glue78.Relax.Realized u V x D E W) ∧
    (Pieces80.QuotientTests D u V.A E W → Pieces80.IndependentTests D u V.A E W) ∧
    (Pieces80.IndependentTests D u V.A E W ↔ Pieces80.Reduced D u V.A E W) ∧
    (Pieces80.Reduced D u V.A E W → Glue78.Relax.Realized u V x D E W)

theorem uniformResult81 (lo:5≤a) (hi:a≤8) (test:ChecksRep (instanceTable a b t) a z)
    (r:Strong79 (instanceTable a b t) a b c n z) : UniformResult81 a b c t n z := by
  have ha:3≤a:=by omega
  obtain ⟨V,x,reg,rz,inj,⟨u,slots,D,ss,eq,re,lg,fl⟩,ap⟩:=r
  let Y:=D.rebase u V.A
  have e1:Y=D.rebase u V.A:=rfl
  have tr:=transfer slots V reg D ss x ap
  obtain ⟨E,cs⟩:=charts_of_transfer slots tr
  have ker0 (i:Fin a): LinearMap.ker (Pic E (D.rebase u V.A) i)=blocks u V.A (killedGroup i) := by
    obtain ⟨_,_,_,_,k⟩:=cs i
    exact k
  obtain ⟨W,run⟩:=D.arrange u V.A E ha test ker0
  refine ⟨V,x,u,D,Y,E,W,reg,rz,inj,slots,ss,eq,re,lg,ap,e1,D.blocks_eq _ _,D.weighted_eq _ _,
    D.exact_intersection _ _,tr,cs,run,all_at u V x D Y E W ha slots lg cs run,
    free_incoming u V x D Y E W ha reg lg cs run,fl,
    Receiver79.prescribe u V x D Y E test reg slots e1 cs fl,
    permitted u V x D Y E lo hi test reg slots ss lg ap e1 cs,
    Global78.rank_recovery D u Y V.Z E W V.v ha run,
    Flex81.equivalence u Y E V x D W test reg slots e1 cs fl,
    Flex81.together u Y E V x D W ha test reg slots lg e1 cs run fl,
    ?_,?_,Pieces80.conclude u Y E V D W x ha test reg slots lg e1 cs run fl⟩
  · have p (i:Fin a) : Prescribed (T:=instanceTable a b t) (a:=a) (z:=z) (i:=i.val) (E i).pair:=by
      obtain ⟨_,lay,_⟩:=cs i
      exact lay.1
    exact Pieces80.from_quotient D u V.A E W slots p ker0
  exact (Pieces80.whole_iff D u V.A E W).trans
    (Pieces80.exact_reduction u Y E V D W
      (Receiver79.prescribe u V x D Y E test reg slots e1 cs fl)).symm

def AtAll81 (a b t:ℕ) :=
  let c:=a+b-2+t
  let n:=expected a b c
  ∃ z,z≤120 ∧ z%15=0 ∧ ChecksRep (instanceTable a b t) a z ∧ LocalGate.High86 (instanceTable a b t) a z ∧ UniformResult81 a b c t n z

theorem atAll81 (co:Core a b t) (edge:¬Edge a b t) (frac:43*b<100*t) : AtAll81 a b t := by
  obtain ⟨z,small,mult,test,h,g⟩:=strong79_upper co edge frac
  exact ⟨z,small,mult,test,h,uniformResult81 co.1 co.2.1 test g⟩

theorem atAllExample81 : AtAll81 8 20000 13337 := by
  obtain ⟨co,e,_,h⟩:=Boundary.high_nonempty
  exact atAll81 co e h.1

#print axioms uniformResult81
#print axioms atAll81
#print axioms atAllExample81
end
end RectangularH3.U2Jan.High77





