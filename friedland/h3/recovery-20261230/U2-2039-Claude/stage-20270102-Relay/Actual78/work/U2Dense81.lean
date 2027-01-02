import U2Regain81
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


def collect (u:Idx T a ↪ Fin n) (E:Nets T a b c n z) (i:Fin a) (I:Index T a z i.val) (g:Fin a) :=
  Finset.univ.filter fun r=>u ⟨g,r⟩ ∈ I.image (labelAt E i)

def Dense (u:Idx T a ↪ Fin n) (E:Nets T a b c n z) (i:Fin a) (I:Index T a z i.val) :=
  ∀g:Fin a,g≠i→g≠prev59 i→g≠killedGroup i→ (collect u E i I g).Nonempty →
    allowance T z g.val < (basicPart (p T z g.val) (collect u E i I g)).card

theorem extracted (u:Idx T a ↪ Fin n) (E:Nets T a b c n z) (i:Fin a) (I:Index T a z i.val)
    (bad:¬Dense u E i I) : ∃d∈I,removable u E i I d := by
  unfold Dense at bad
  push Not at bad
  obtain ⟨g,gi,gj,gk,⟨r,hr⟩,cap⟩:=bad
  obtain ⟨d,hd,eq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hr).2
  refine ⟨d,hd,g,r,collect u E i I g,gi,gj,gk,cap,eq,hr,?_⟩
  intro j hj s e
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨j,hj,e⟩⟩
variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)



variable (L:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K)


def Critical (u:Idx T a ↪ Fin n) (E:Nets T a b c n z) (i:Fin a) (I:Index T a z i.val) :=
  OnlyBasic (i:=i) I ∧ Dense u E i I ∧ ¬Available u E i I

theorem critical_iff (slots:SlotsOf (instanceTable a b t) a n u)
    (pr:Prescribed (T:=(instanceTable a b t)) (a:=a) (z:=z) (i:=i.val) (E i).pair)
    (full:∀j:Fin a,j≠killedGroup i→(U j).map (Pic E (D.rebase u Y) i)=⊤)
    (fl:D.Flexible) (adr:Addresses u E i hp) :
    (∀ I,TryOne D u Y E W i h hp I) ↔
    (∀ I,Critical u E i I → TryOne D u Y E W i h hp I) := by
  refine ⟨fun r I _=>r I,?_⟩
  intro r
  apply (basic_iff D u Y E W i h hp slots pr full).mpr
  intro I
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro basic
    by_cases a0:Available u E i I
    · exact quota D u Y E W i h hp fl full I a0
    by_cases d0:Dense u E i I
    · exact r I ⟨basic,d0,a0⟩
    obtain ⟨d,hd,rm⟩:=extracted u E i I d0
    exact regain D u Y E W i h hp adr fl full I d hd rm
      (ih _ (Finset.erase_ssubset hd) (fun j e=>basic j (Finset.mem_of_mem_erase e)))

#print axioms extracted
#print axioms critical_iff

end Flex81
end
end RectangularH3.U2Jan.High77

