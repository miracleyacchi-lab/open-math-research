import U2Add81
import U2Hold81
import U2Locate81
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


theorem one (slots:SlotsOf (instanceTable a b t) a n u)
    (pr:Prescribed (T:=(instanceTable a b t)) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (full:∀j:Fin a,j≠killedGroup i→(U j).map (Pic E (D.rebase u Y) i)=⊤)
    (I:Index (instanceTable a b t) a z i.val)
    (d:Fin (flexible (instanceTable a b t) a z i.val)) (hd:Sum.inr d∉I)
    (g:TryOne D u Y E W i h hp I) :
    TryOne D u Y E W i h hp (insert (.inr d) I) := by
  obtain ⟨L,s,Z,ok,t⟩:=g
  obtain ⟨y,e⟩:=add _ _ _ _ _ _ hd t
  obtain ⟨x,eq,good,off⟩:=locate u slots _ pr d
  obtain ⟨H,gl,fix,set,no⟩:=at_one u Y _ L D ok full _ x eq good off y
  refine ⟨H,s,Z,gl,?_⟩
  rw [constant_image D W i h hp L H fix s]
  apply e _ set
  intro j ne
  apply no
  intro eq
  exact ne (Sum.inr.inj ((E i).pair.right.row.injective eq))

def OnlyBasic (I:Index T a z i.val) := ∀d,Sum.inr d∉I

theorem basic_iff (slots:SlotsOf (instanceTable a b t) a n u)
    (pr:Prescribed (T:=(instanceTable a b t)) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (full:∀j:Fin a,j≠killedGroup i→(U j).map (Pic E (D.rebase u Y) i)=⊤) :
    (∀ I,TryOne D u Y E W i h hp I) ↔
    (∀ I,OnlyBasic (i:=i) I → TryOne D u Y E W i h hp I) := by
  refine ⟨fun g I _=>g I,?_⟩
  intro f I
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases h0:OnlyBasic (i:=i) I
    · exact f I h0
    unfold OnlyBasic at h0
    push Not at h0
    obtain ⟨d,hd⟩:=h0
    have e:=one D u Y E W i h hp slots pr full _ d (Finset.notMem_erase _ _)
      (ih _ (Finset.erase_ssubset hd))
    rwa [Finset.insert_erase hd] at e

#print axioms one
#print axioms basic_iff

end Flex81
end
end RectangularH3.U2Jan.High77

