import U2Block81
import U2Core81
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


def removable (u:Idx T a ↪ Fin n) (E:Nets T a b c n z) (i:Fin a) (I:Index T a z i.val)
    (d:Last T a z i.val) :=
  ∃ (g:Fin a) (r:Fin (T.M g.val)) (J:Finset (Fin (T.M g.val))),
    g≠i ∧ g≠prev59 i ∧ g≠killedGroup i ∧
    (basicPart (p T z g.val) J).card≤allowance T z g.val ∧
    labelAt E i d=u ⟨g,r⟩ ∧ r∈J ∧
    ∀j∈I,∀s,labelAt E i j=u ⟨g,s⟩ → s∈J

theorem inj_labels (E:Nets T a b c n z) (i:Fin a) :
    Function.Injective (labelAt E i) := by
  intro x y e
  exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj ((E i).pair.right.row.injective e))))
variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)



variable (L:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K)


theorem regain (adr:Addresses u E i hp)
    (fl:D.Flexible)
    (full:∀j:Fin a,j≠killedGroup i→(U j).map (Pic E (D.rebase u Y) i)=⊤)
    (I:Index (instanceTable a b t) a z i.val)
    (d:Last (instanceTable a b t) a z i.val) (hd:d∈I)
    (rm:removable u E i I d) (hit:TryOne D u Y E W i h hp (I.erase d)) :
    TryOne D u Y E W i h hp I := by
  obtain ⟨g,r,J,gi,gj,gk,room,atd,mem,other⟩:=rm
  obtain ⟨L,s,Z,legal,suc⟩:=hit
  let S:=(Repeat.Fill.Shared.adapt (replaceY (imageData D W i h hp L s)
    (imageY D u Y E i L)) Z).core h
  obtain ⟨y,e⟩:=grow S (Sum.elim (spare (imageY D u Y E i L)) (rest (imageY D u Y E i L)))
     (I.erase d) d (Finset.notMem_erase _ _) suc
  obtain ⟨H,gl,fix,set,eq⟩:=block_step D u Y _ L fl legal g (full _ gk) J room r mem y
  refine ⟨H,s,Z,gl,?_⟩
  unfold testOne
  rw [fixed_core D u Y E W i h hp L H adr (fix i (Ne.symm gi)) (fix _ (Ne.symm gj)) s]
  rw [Finset.insert_erase hd] at e
  refine e _ ?_ ?_
  · rw [tail_image,atd]
    exact set
  intro j hj
  rw [tail_image,tail_image]
  refine eq _ (fun t=>(Finset.mem_erase.mp hj).1 (inj_labels E i (t.trans atd.symm)))
    (other _ (Finset.mem_erase.mp hj).2)

#print axioms inj_labels
#print axioms regain

end Flex81
end
end RectangularH3.U2Jan.High77

