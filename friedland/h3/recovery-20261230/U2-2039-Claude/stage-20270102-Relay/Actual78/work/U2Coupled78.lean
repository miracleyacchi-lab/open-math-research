import U2Columns78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3200000
variable {a b c t n z : ℕ} {T:Table}

open Assembly
variable (u:Idx (instanceTable a b t) a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ)
   (D:Assembly (instanceTable a b t) a b z (blocks u V.A))
   (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)

/-- These are concrete columns computed from the common array of physical
points, including the truncated and repeated directions. -/
def At78 (i:Fin a) :=
  ∃ (h:((site (instanceTable a b t) z i.val)).Ok) (hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val),
    let R:=D.localData u Y E W V.v i h hp
    let C0:=D.commonCols Y E W i
    let C1:=D.lastCols Y E W i h
    Addresses u E i hp ∧ links h R C0 C1 ∧
    (((site (instanceTable a b t) z i.val)).f=1 → finrank ℂ ↥(span ℂ (Set.range C0) ⊔ span ℂ (Set.range C1)) =
      min ((site (instanceTable a b t) z i.val)).K (((site (instanceTable a b t) z i.val)).g+((site (instanceTable a b t) z i.val)).b)) ∧
    (((site (instanceTable a b t) z i.val)).e=1 → ∀ j:Fin ((site (instanceTable a b t) z i.val)).d, j.val<((site (instanceTable a b t) z i.val)).d-((site (instanceTable a b t) z i.val)).r → (W i j).val∈(D.f i).E) ∧
    ((E i).pair.Projected h R Y V.Z ↔ fills h R (py Y E i) (pz E i V.Z))

theorem all_at (ha:3≤a) (slots:SlotsOf (instanceTable a b t) a n u) (lg:D.Large)
    (cs:Charts78 u V x Y E) (run:D.Routed u Y E W) : ∀ i,At78 u V D Y E W i := by
  intro i
  obtain ⟨h,lay,pj,q,ker⟩:=cs i
  obtain ⟨hp,adr⟩:=positions u E i slots lay
  refine ⟨h,hp,adr,D.connected u Y E W V.v i run h hp,
    D.columns_max u Y E W i ha lg run ker h,?_,?_⟩
  · intro e j small
    exact D.omission u Y E W i run ha h e j (fun mem=>Nat.not_le_of_lt small
      ((truncation h e j).mp mem))
  have g:=D.active u Y E W V.v i h hp (py Y E i) (pz E i V.Z)
  exact ⟨fun h0=>g.mp h0.2.2,fun l=>⟨q,pj.2.1,g.mpr l⟩⟩

def Datasheet (a b c t n z:ℕ) : Prop :=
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
    ∀ i,At78 u V D Y E W i

theorem coupled78 (ha:3≤a) (test:ChecksRep (instanceTable a b t) a z) (s:Strong78 (instanceTable a b t) a b c n z) :
    Datasheet a b c t n z := by
  obtain ⟨V,x,reg,rz,inj,⟨u,slots,D,ss,eq,re,lg⟩,ap⟩:=s
  have tr:=transfer slots V reg D ss x ap
  obtain ⟨E,cs⟩:=charts_of_transfer slots tr
  have ker (i:Fin a): LinearMap.ker (Pic E (D.rebase u V.A) i)=blocks u V.A (killedGroup i) := by
    obtain ⟨_,_,_,_,k⟩:=cs i
    exact k
  obtain ⟨W,run⟩:=D.arrange u V.A E ha test ker
  exact ⟨V,x,u,D,D.rebase u V.A,E,W,reg,rz,inj,slots,ss,eq,re,lg,ap,rfl,
    D.blocks_eq _ _,D.weighted_eq _ _,D.exact_intersection _ _,tr,cs,run,
    all_at u V x D _ E W ha slots lg cs run⟩

def Actual78 (a b t:ℕ) :=
  let c:=a+b-2+t
  let n:=expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep (instanceTable a b t) a z ∧ LocalGate.High86 (instanceTable a b t) a z ∧ Datasheet a b c t n z

theorem actual78 (co:Core a b t) (edge:¬Edge a b t) (frac:43*b<100*t) : Actual78 a b t := by
  obtain ⟨z,small,mult,test,h,g⟩:=strong78_upper co edge frac
  exact ⟨z,small,mult,test,h,coupled78 (by have := co.1;omega) test g⟩

theorem actual78_example : Actual78 8 20000 13337 := by
  obtain ⟨co,e,_,h⟩:=Boundary.high_nonempty
  exact actual78 co e h.1

#print axioms all_at
#print axioms coupled78
#print axioms actual78
#print axioms actual78_example
end
end RectangularH3.U2Jan.High77
