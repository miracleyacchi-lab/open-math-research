import U2Modify79
import U2Strong79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable (u:Idx T a ↪ Fin n) (V:Data n b c ℂ) (x:Coord → ℂ)
   (D:Assembly T a b z (blocks u V.A)) (Y:Matrix (Fin n) (Fin b) ℂ)
   (E:Nets T a b c n z)

/-- On any admissible set of physical labels, one receiver may prescribe
the projected second vectors without moving the entire killed block.
Only the two fixed subspaces in each group need to be protected. -/
def Free :=
  ∀ i:Fin a,
    let Q:=Pic E Y i
    ∀ (I:∀j:Fin a,Finset (Fin (T.M j.val))), Allowed T z i I →
    ∀ (y:∀ j:Fin a,↥(I j) → C (T.K i.val)) (G:Family78 T a b),
    Legal D G → G (killedGroup i)=(D.f (killedGroup i)).φ →
    ∃ F:Family78 T a b,
      Legal D F ∧ (∀j,I j=∅ → F j=G j) ∧
      (∀j,∀w∈(D.f j).W ⊔ latent D j,F j w=G j w) ∧
      Pic E (Glue78.place u V.A F) i=Q ∧
      ∀j,∀l:↥(I j),Pic E (Glue78.place u V.A F) i
         (Glue78.place u V.A F (u ⟨j,l.val⟩))=y j l

theorem prescribe (test:ChecksRep T a z) (reg:Regular V.A)
    (slots:SlotsOf T a n u) (eq:Y=D.rebase u V.A)
    (cs:Charts78 u V x Y E) (fl:D.Flexible) : Free u V D Y E := by
  intro i Q I ok y G good hg
  obtain ⟨F,legal,keep,fix,e⟩:=modify D Q fl i (all_onto u V x Y E test reg cs i) I ok y G good
  obtain ⟨_,lay,_⟩:=cs i
  have proj:Pic E (Glue78.place u V.A F) i=Q:=by
    unfold Q
    rw [eq]
    exact kill_place D u V.A F slots (E i).pair lay.1 ((keep _ ok.1).trans hg)
  refine ⟨F,legal,keep,fix,proj,?_⟩
  intro j l
  have el:Glue78.place u V.A F (u ⟨j,l.val⟩)=F j (Pi.single l.val 1):=
    u.injective.extend_apply (fun q:Idx T a=>F q.1 (Pi.single q.2 1)) V.A ⟨j,l.val⟩
  rw [proj,el]
  exact e _ _

/-- Exact arithmetic alternative (86) in terms of the number of freely settable
basic coordinates in each sender. -/
theorem widths (test:ChecksRep T a z) (i:Fin a) :
    let v:=CentralRep.extra (T.K i.val) (T.l i.val) (p T z i.val) (T.d i.val+1)
    (a-3)*T.K i.val≤delta T z i.val ∨
    (T.l i.val≤p T z i.val ∧ (a-3)*v≤delta T z i.val ∧ ∀j:Fin a,v≤allowance T z j.val) := by
  have w:=(test _ i.isLt).2.2.2.2.2.2.2.2
  rcases w with h|⟨r,t,k⟩
  · exact .inl h
  refine .inr ⟨r,t,fun j=>?_⟩
  have := k _ j.isLt
  unfold allowance
  omega

#print axioms prescribe
#print axioms widths
end Receiver79
end
end RectangularH3.U2Jan.High77
