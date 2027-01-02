import U2Move78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2600000
variable {a b c t n z : ℕ} {T:Table}

open Assembly
variable (u:Idx (instanceTable a b t) a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ)
   (D:Assembly (instanceTable a b t) a b z (blocks u V.A))
   (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)

def FreeIncoming (i:Fin a) :=
  let j:=prev59 i
  let Q:=Pic E Y i
  let A:=blocks u V.A i
  let h:=((instanceTable a b t)).d j.val-kept (instanceTable a b t) z j.val
  Function.Surjective (Q.domRestrict A) ∧
  Reach A Q (D.f j).W (D.f j).φ (D.S j).s (D.S j).x (D.S j).y ((site (instanceTable a b t) z i.val)).g h

theorem free_incoming (ha:3≤a) (reg:Regular V.A) (lg:D.Large)
    (cs:Charts78 u V x Y E) (run:D.Routed u Y E W) : ∀ i,FreeIncoming u V D Y E i := by
  intro i
  obtain ⟨h,lay,_,q,ker⟩:=cs i
  have sur:=onto_local u reg (E i).pair lay.1 Y q ker h
  have im:=(run i).1
  exact ⟨sur,reach _ _ _ _ _ _ _ sur im.full im.partialRank (D.maximum_at u Y E W i ha lg run ker)⟩

def Reachable78 (a b c t n z:ℕ) : Prop :=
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
    (∀ i,At78 u V D Y E W i) ∧ ∀ i,FreeIncoming u V D Y E i

theorem reachable78 (ha:3≤a) (g:Datasheet a b c t n z) : Reachable78 a b c t n z := by
  obtain ⟨V,x,u,D,Y,E,W,reg,rz,inj,slots,ss,eq,re,lg,ap,e1,e2,we,a0,tr,cs,run,at0⟩:=g
  exact ⟨V,x,u,D,Y,E,W,reg,rz,inj,slots,ss,eq,re,lg,ap,e1,e2,we,a0,tr,cs,run,at0,
    free_incoming u V x D Y E W ha reg lg cs run⟩

def Band78 (a b t:ℕ) :=
  let c:=a+b-2+t
  let n:=expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep (instanceTable a b t) a z ∧ LocalGate.High86 (instanceTable a b t) a z ∧ Reachable78 a b c t n z

theorem band78 (co:Core a b t) (edge:¬Edge a b t) (frac:43*b<100*t) : Band78 a b t := by
  obtain ⟨z,small,mult,test,h,g⟩:=actual78 co edge frac
  exact ⟨z,small,mult,test,h,reachable78 (by have := co.1;omega) g⟩

theorem example78 : Band78 8 20000 13337 := by
  obtain ⟨co,e,_,h⟩:=Boundary.high_nonempty
  exact band78 co e h.1

#print axioms free_incoming
#print axioms reachable78
#print axioms band78
#print axioms example78
end
end RectangularH3.U2Jan.High77
