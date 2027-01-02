import U2ManyTests80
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
namespace Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly

abbrev Last (T:Table) (a z i:ℕ):=Spare T a z i ⊕ Fin (flexible T a z i)
variable (u:Idx T a ↪ Fin n) (E:Nets T a b c n z) (i:Fin a)

abbrev adapY {a b c n z:ℕ} {T:Table} (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets T a b c n z) (i:Fin a) :=
  fun j:AtPoint T a z i.val=>Pic E Y i (Y ((E i).pair.right.keep j))

def labelAt (j:Last T a z i.val) := (E i).pair.right.keep (.inr (.inr (.inr j)))

theorem label_eq (Y:Matrix (Fin n) (Fin b) ℂ) (j:Last T a z i.val) :
    Sum.elim (spare (adapY Y E i)) (rest (adapY Y E i)) j = Pic E Y i (Y (labelAt E i j)) := by
  cases j <;> rfl

def Available (I:Index T a z i.val) :=
  ∃ (r:ℕ) (_:Fin r ↪ Fin (T.K i.val)) (w:Fin r ↪ Idx T a)
    (J:∀j:Fin a,Finset (Fin (T.M j.val))),
    T.K i.val*T.l i.val≤r*T.l i.val+Iᶜ.card ∧ Allowed T z i J ∧
    ∀ k:Fin r,(w k).2∈J (w k).1 ∧ ∃j∈I,labelAt E i j=u (w k)

theorem small (I:Index T a z i.val) (h:T.K i.val*T.l i.val ≤ Iᶜ.card) : Available u E i I := by
  refine ⟨0,⟨Fin.elim0,fun j=>Fin.elim0 j⟩,⟨Fin.elim0,fun j=>Fin.elim0 j⟩,fun _=>∅,
    by simpa using h,⟨rfl,fun j=>by simp [basicPart]⟩,fun k=>Fin.elim0 k⟩

variable (V:Data n b c ℂ) (D:Assembly T a b z (blocks u V.A)) (Y:Matrix (Fin n) (Fin b) ℂ)

theorem assign (free:Free u V D Y E) (I:Index T a z i.val) (poss:Available u E i I) :
    ∃ (F:Family78 T a b) (r:ℕ) (e:Fin r ↪ Fin (T.K i.val)),
      Legal D F ∧ T.K i.val*T.l i.val≤r*T.l i.val+Iᶜ.card ∧
      ∀k:Fin r,∃j∈I,
        Sum.elim (spare (adapY (Glue78.place u V.A F) E i)) (rest (adapY (Glue78.place u V.A F) E i)) j=eu (e k) := by
  obtain ⟨r,e,w,J,cap,ok,index⟩:=poss
  let t:=Function.extend w (fun k=>eu (e k)) (0:Idx T a → C (T.K i.val))
  let y:=fun j:Fin a=>fun k:↥(J j)=>t ⟨j,k.val⟩
  obtain ⟨F,g,_,_,_,eq⟩:=free i J ok y (original D) (legal_original D) rfl
  refine ⟨F,r,e,g,cap,?_⟩
  intro k
  obtain ⟨h,j,hj,q⟩:=index k
  refine ⟨j,hj,?_⟩
  rw [label_eq E i,q]
  exact (eq (w k).1 ⟨(w k).2,h⟩).trans (w.injective.extend_apply (fun k=>eu (e k)) _ k)

#print axioms small
#print axioms assign
end Pieces80
end
end RectangularH3.U2Jan.High77
