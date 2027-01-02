import U2Actual82
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
open RectangularH3.DuetU2 Global78 Assembly Glue78 Glue78.Relax
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3000000
namespace Tangent82
variable {a b c t n z : ℕ} {T : Table} {i : Fin a}

open Pieces80 Flex81 Receiver79

variable (u:Idx (instanceTable a b t) a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ)
    (D:Assembly (instanceTable a b t) a b z (blocks u V.A))
    (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)

theorem realized_grid (ha:3≤a) (test:ChecksRep (instanceTable a b t) a z)
    (reg:Regular V.A) (slots:SlotsOf (instanceTable a b t) a n u)
    (h:Glue78.Relax.Realized u V x D E W) : GridSpan a b c n := by
  obtain ⟨F,pr,Z,v,rz,_,_,eq,mem,cs,_,_,full⟩:=h
  exact actual_grid (renewed D F pr) u V x Z E W v ha test reg slots rz eq mem cs full

def Failure :=
  ∃ (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok)
      (hp:(site (instanceTable a b t) z i.val).P≤(instanceTable a b t).M i.val)
      (I:Index (instanceTable a b t) a z i.val),
    Addresses u E i hp ∧ Slim D u V.A E W i h hp I ∧ ¬TryOne D u V.A E W i h hp I

theorem failure_iff (slots:SlotsOf (instanceTable a b t) a n u)
    (cs:Charts78 u V x (D.rebase u V.A) E) :
    Failure u V D E W ↔ ¬Tests D u V.A E W := by
  constructor
  · rintro ⟨i,h,hp,I,_,sl,fail⟩ all
    obtain ⟨_,_,_,r⟩:=all i
    exact fail (r I sl)
  intro bad
  by_contra no
  apply bad
  intro i
  obtain ⟨h,lay,_⟩:=cs i
  obtain ⟨hp,ad⟩:=positions u E i slots lay
  refine ⟨h,hp,ad,fun I sl=>?_⟩
  by_contra fail
  exact no ⟨i,h,hp,I,ad,sl,fail⟩

theorem tests_grid (ha:3≤a) (test:ChecksRep (instanceTable a b t) a z)
    (reg:Regular V.A) (slots:SlotsOf (instanceTable a b t) a n u)
    (lg:D.Large) (cs:Charts78 u V x (D.rebase u V.A) E)
    (run:D.Routed u (D.rebase u V.A) E W) (fl:D.Flexible)
    (h:Tests D u V.A E W) : GridSpan a b c n :=
  realized_grid u V x D E W ha test reg slots
    (Flex81.together u _ E V x D W ha test reg slots lg rfl cs run fl h)

def Obstruction (a b c t n:ℕ) :=
  ∃ z,z≤120 ∧ z%15=0 ∧ ChecksRep (instanceTable a b t) a z ∧
    LocalGate.High86 (instanceTable a b t) a z ∧
    ∃ (V:Data n b c ℂ) (x:Coord → ℂ) (u:Idx (instanceTable a b t) a ↪ Fin n)
      (D:Assembly (instanceTable a b t) a b z (blocks u V.A))
      (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases),
    Regular V.A ∧ Regular V.Z ∧ Function.Injective V.s ∧ SlotsOf (instanceTable a b t) a n u ∧
    D.Large ∧ D.Flexible ∧ Applied a z (instanceTable a b t) V x ∧
    Charts78 u V x (D.rebase u V.A) E ∧ D.Routed u (D.rebase u V.A) E W ∧
    (∀ i,At78 u V D (D.rebase u V.A) E W i) ∧ (∀ i,FreeIncoming u V D (D.rebase u V.A) E i) ∧
    Receiver79.Free u V D (D.rebase u V.A) E ∧
    ¬Glue78.Relax.Realized u V x D E W ∧ ¬Reduced D u V.A E W ∧ Failure u V D E W

theorem alternative (co:Core a b t) (ne:¬Edge a b t) (frac:43*b<100*t) :
    let c:=a+b-2+t
    let n:=expected a b c
    GridSpan a b c n ∨ Obstruction a b c t n := by
  dsimp only
  by_cases g:GridSpan a b (a+b-2+t) (expected a b (a+b-2+t))
  · exact Or.inl g
  right
  obtain ⟨z,sm,md,test,high,V,x,u,D,Y,E,W,reg,rz,inj,slots,_,_,_,lg,ap,
    rfl,_,_,_,_,cs,run,at0,free,fl,pr,_,_,_,ok,_,_,red⟩:=atAll81 co ne frac
  have no:¬Glue78.Relax.Realized u V x D E W :=
    fun r=>g (realized_grid u V x D E W (le_trans (by decide) co.1) test reg slots r)
  exact ⟨z,sm,md,test,high,V,x,u,D,E,W,reg,rz,inj,slots,lg,fl,ap,cs,run,at0,free,pr,
    no,fun h=>no (red h),(failure_iff u V x D E W slots cs).mpr (fun h=>no (ok h))⟩

#print axioms realized_grid
#print axioms tests_grid
#print axioms failure_iff
#print axioms alternative

end Tangent82
end
end RectangularH3.U2Jan.High77

