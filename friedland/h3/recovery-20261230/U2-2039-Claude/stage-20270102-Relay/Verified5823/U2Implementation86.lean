import U2Wire86
import U2Inter86
namespace RectangularH3.U2Jan.Repeat.Physical
open RectangularH3.DuetU2 Module Submodule Matrix Fill Fill.Shared
open CentralRounding CentralPlan CentralCycle
noncomputable section
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 22000000
variable {a b c t n s m D z : ℕ} {T : Table} {I:Type}

def Applied (a z:ℕ) (T:Table) (V:Data n b c ℂ) (x:Coord → ℂ) :=
  ∀ i:Fin a, ∃ (h:(site T z i.val).Ok) (E:Net T a b c n z i.val),
    Layout T a b c n z i.val E ∧
    (E.base V.A).det≠0 ∧ Function.Injective (E.basic V.A) ∧
    (∀ w, w∈E.W V.A ↔ E.basic V.A w∈E.support V.A ⊔ E.remaining V.A) ∧
    E.pair.Projected h (E.wired V ((own T a z i.val).ev x)) V.A V.Z

theorem prescribed86 [Fintype I] (env : CentralCycle.Params a b c t n s m D)
    (test : ChecksRep (tab a b c t n s m D) a z) (D0 : I → Task n b c) :
    ∃ (V:Data n b c ℂ) (x:Coord → ℂ),
      Regular V.A ∧ Regular V.Z ∧ Function.Injective V.s ∧
      (∀ j, (D0 j).E.Holds V) ∧ Applied a z (tab a b c t n s m D) V x := by
  let R:=tab a b c t n s m D
  let h := fun i:Fin a => tab_ok env test i.isLt
  obtain ⟨x,hx⟩:=(together86 env test).get
  have obtainE (i:Fin a) : ∃ E:Net R a b c n z i.val, Layout R a b c n z i.val E :=
    layout (fit env test i.isLt) rfl (h i)
  choose E f using obtainE
  have run (i:Fin a) := (E i).run_open (h i) ((own R a z i.val).ev x)
    (atU (spareY R a z i.val) x) (hx i)
  obtain ⟨y,⟨d,e,k,g⟩,r⟩:=((all_open D0).both (Often.all run)).get
  let V:=read y (universal n b c)
  refine ⟨V,x,d,e,k,g,?_⟩
  intro i
  have det:=(r i).1
  exact ⟨h i,E i,f i,det,(E i).independent_basic V.A det,(E i).geometric V.A det,
    (E i).pair.projected _ _ _ _ (r i).2⟩

theorem table86 (env : CentralCycle.Params a b c t n s m D)
    (test : ChecksRep (tab a b c t n s m D) a z) :
    ∃ (V:Data n b c ℂ) (x:Coord → ℂ),
      Regular V.A ∧ Regular V.Z ∧ Function.Injective V.s ∧
      Applied a z (tab a b c t n s m D) V x := by
  obtain ⟨V,x,y,w,v,_,p⟩:=prescribed86 env test (fun j:Fin 0 => Fin.elim0 j)
  exact ⟨V,x,y,w,v,p⟩

#print axioms prescribed86
#print axioms table86
end
end RectangularH3.U2Jan.Repeat.Physical
