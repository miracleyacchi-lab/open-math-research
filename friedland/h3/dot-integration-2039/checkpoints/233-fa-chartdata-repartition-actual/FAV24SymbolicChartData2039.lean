import FAV24SymbolicPacketPartition2039
import FAV24CommonGrid2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix

/-- The actual owner/group/position indexing of one V24 packet plan.
Only original partition sizes, two actual destinations and the selected
bit mask are data; all physical labels are carried by the two explicit
coordinate equivalences. -/
structure OwnerSystem2039 (a b r : ℕ) where
  M : Fin a→ℕ
  d : Fin a→ℕ
  ng : Fin a→ℕ
  next : Fin a → Fin a
  noFix : ∀i,next i≠i
  labels : (Σi:Fin a,Fin (M i))≃Fin r
  partitions : ∀i,OwnerPacketPartition2039 (M i) (d i) (Fin (ng i))
  sizeEq : ∀i,b-M (next i)+d i=M i
  nextBound : ∀i,M (next i)≤b
  sendA : ∀i,Fin (ng i) → Fin a
  sendB : ∀i,Fin (ng i) → Fin a
  awayA : ∀i g,sendA i g≠i ∧ sendA i g≠next i
  awayB : ∀i g,sendB i g≠i ∧ sendB i g≠next i
  bits : ∀i,Fin (ng i)→ℕ

namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)

def owner (u : Fin r) : Fin a := (D.labels.symm u).1
def ownerPos (u : Fin r) : Fin (D.M (D.owner u)) := (D.labels.symm u).2
def mark (i : Fin a) (p : Fin (D.M i)) : Fin r := D.labels ⟨i,p⟩
theorem owner_mark (i : Fin a) (p : Fin (D.M i)) : D.owner (D.mark i p)=i := by
  simp [owner,mark]

def groupPos (u : Fin r) : Σg:Fin (D.ng (D.owner u)),
    Fin ((D.partitions (D.owner u)).k g+(D.partitions (D.owner u)).q g) :=
  (D.partitions (D.owner u)).coords.symm (D.ownerPos u)
abbrev Group := Σi:Fin a,Fin (D.ng i)
def group (u : Fin r) : D.Group := ⟨D.owner u,(D.groupPos u).1⟩
def localK (u : Fin r) : ℕ := (D.partitions (D.owner u)).k (D.groupPos u).1
def localQ (u : Fin r) : ℕ := (D.partitions (D.owner u)).q (D.groupPos u).1
def localPos (u : Fin r) : Fin (D.localK u+D.localQ u) := (D.groupPos u).2

def groupMark (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g+(D.partitions i).q g)) : Fin r :=
  D.mark i ((D.partitions i).mark g u)

theorem groupMark_inj (i : Fin a) (g : Fin (D.ng i)) :
    Function.Injective (D.groupMark i g) := by
  intro x y h
  apply (D.partitions i).mark_inj g
  exact eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective h)).2

theorem selfMark (u : Fin r) : D.groupMark (D.owner u) (D.groupPos u).1 (D.groupPos u).2=u := by
  unfold groupMark OwnerPacketPartition2039.mark
  change D.labels ⟨D.owner u,(D.partitions (D.owner u)).coords (D.groupPos u)⟩=u
  rw [show (D.partitions (D.owner u)).coords (D.groupPos u)=D.ownerPos u by
    unfold groupPos;exact Equiv.apply_symm_apply _ _]
  change D.labels (D.labels.symm u)=u
  exact Equiv.apply_symm_apply _ _

/-- Flatten the two physical coordinate equivalences to a single
actual packet-label equivalence. Its inverse is not a new label set. -/
def groupSize (g : D.Group) : ℕ := (D.partitions g.1).k g.2+(D.partitions g.1).q g.2
def flattenGroup : (Σg:D.Group,Fin (D.groupSize g)) → Fin r :=
  fun x=>D.groupMark x.1.1 x.1.2 x.2
def unflattenGroup (u : Fin r) : Σg:D.Group,Fin (D.groupSize g) :=
  ⟨D.group u,D.localPos u⟩
theorem flattened_right (u : Fin r) : D.flattenGroup (D.unflattenGroup u)=u := D.selfMark u
theorem flattened_left (x : Σg:D.Group,Fin (D.groupSize g)) :
    D.unflattenGroup (D.flattenGroup x)=x := by
  rcases x with ⟨⟨i,g⟩,u⟩
  let repack : (Σi:Fin a,Fin (D.M i)) → (Σg:D.Group,Fin (D.groupSize g)) :=
    fun z=>let v:=(D.partitions z.1).coords.symm z.2
           ⟨⟨z.1,v.1⟩,v.2⟩
  let z : Σi:Fin a,Fin (D.M i) := ⟨i,(D.partitions i).coords ⟨g,u⟩⟩
  change repack (D.labels.symm (D.labels z))=⟨⟨i,g⟩,u⟩
  calc
    _ = repack z := congrArg repack (D.labels.symm_apply_apply z)
    _ = _ := congrArg (fun v:(Σj:Fin (D.ng i),
          Fin ((D.partitions i).k j+(D.partitions i).q j))=> 
          (⟨⟨i,v.1⟩,v.2⟩ : Σg:D.Group,Fin (D.groupSize g)))
        ((D.partitions i).coords.symm_apply_apply ⟨g,u⟩)
def groupEquiv : (Σg:D.Group,Fin (D.groupSize g))≃Fin r :=
  ⟨D.flattenGroup,D.unflattenGroup,D.flattened_left,D.flattened_right⟩

theorem group_mark (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g+(D.partitions i).q g)) :
    D.group (D.groupMark i g u)=⟨i,g⟩ := by
  have h := D.flattened_left ⟨⟨i,g⟩,u⟩
  exact congrArg Sigma.fst h

theorem localPos_mark_val (i : Fin a) (g : Fin (D.ng i))
    (u : Fin ((D.partitions i).k g+(D.partitions i).q g)) :
    (D.localPos (D.groupMark i g u)).val=u.val := by
  have h := D.flattened_left ⟨⟨i,g⟩,u⟩
  exact congrArg (fun x:Σg:D.Group,Fin (D.groupSize g)=>x.2.val) h

private theorem sigma_pos_cast2039 {G : Type*} {n : G→ℕ} {g h : G}
    (e : g=h) (u : Fin (n g)) :
    (⟨g,u⟩ : Σg:G,Fin (n g))=⟨h,Fin.cast (congrArg n e) u⟩ := by
  subst h
  rfl

/-- A literal mark in the same packet always has exactly one position
in that packet. This is the only admissible cross-label transport of a
local coefficient formula. -/
theorem sameGroup_position (u x : Fin r) (h : D.group x=D.group u) :
    ∃j:Fin (D.localK u+D.localQ u),
      D.groupMark (D.owner u) (D.groupPos u).1 j=x := by
  let j : Fin (D.groupSize (D.group u)) :=
    Fin.cast (congrArg D.groupSize h) (D.localPos x)
  have eq : (⟨D.group x,D.localPos x⟩ : Σg:D.Group,Fin (D.groupSize g))=
      ⟨D.group u,j⟩ := by
    exact sigma_pos_cast2039 (n:=D.groupSize) h (show Fin (D.groupSize (D.group x)) from D.localPos x)
  refine ⟨j,?_⟩
  change D.flattenGroup ⟨D.group u,j⟩=x
  rw [←eq]
  exact D.selfMark x

abbrev Transfer := Σu:Fin r,Fin (D.d (D.owner u))
abbrev Pair := {q:Fin r×Fin r//D.owner q.1=D.owner q.2}
def pickPos (p : D.Transfer) : Fin (D.M (D.owner p.1)) :=
  (D.partitions (D.owner p.1)).chosen (D.groupPos p.1).1 (D.groupPos p.1).2 p.2
def source (p : D.Transfer) : Fin r := D.mark (D.owner p.1) (D.pickPos p)
def evalMark (p : D.Transfer) : Fin r := p.1
theorem sourceSame (p : D.Transfer) : D.owner (D.source p)=D.owner (D.evalMark p) := by
  unfold source evalMark
  exact D.owner_mark _ _
theorem sourceNotEval (p : D.Transfer) : D.source p≠D.evalMark p := by
  intro h
  have he := (D.selfMark p.1).symm
  have hh : D.mark (D.owner p.1) (D.pickPos p)=
      D.mark (D.owner p.1) ((D.partitions (D.owner p.1)).mark (D.groupPos p.1).1 (D.groupPos p.1).2) :=
    h.trans he
  have eq : D.pickPos p=(D.partitions (D.owner p.1)).mark (D.groupPos p.1).1 (D.groupPos p.1).2 :=
    eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective hh)).2
  exact (D.partitions (D.owner p.1)).chosen_ne (D.groupPos p.1).1 (D.groupPos p.1).2 p.2 eq.symm

noncomputable section

/-- Genuine complementary source/successor basis for the actual eval
mark, built by the established finite complement construction. -/
def sourceEquiv (u : Fin r) :
    Fin (b-D.M (D.next (D.owner u)))⊕Fin (D.d (D.owner u))≃Fin (D.M (D.owner u)) :=
  (D.partitions (D.owner u)).selectedEquiv (D.sizeEq (D.owner u)) (D.groupPos u).1 (D.groupPos u).2

theorem sourceEquiv_selected (p : D.Transfer) :
    D.sourceEquiv p.1 (.inr p.2)=D.pickPos p :=
  (D.partitions (D.owner p.1)).selectedEquiv_inr (D.sizeEq (D.owner p.1)) _ _ _

def basisEquiv (u : Fin r) : Fin b≃Fin (b-D.M (D.next (D.owner u)))⊕Fin (D.M (D.next (D.owner u))) :=
  (finCongr (Nat.sub_add_cancel (D.nextBound (D.owner u))).symm).trans finSumFinEquiv.symm

def basis (p : D.Transfer) (i : Fin b) : Fin r :=
  Sum.elim (fun j=>D.mark (D.owner p.1) (D.sourceEquiv p.1 (.inl j)))
    (D.mark (D.next (D.owner p.1))) (D.basisEquiv p.1 i)

def src (p : D.Transfer) (i : Fin b) : Bool :=
  match D.basisEquiv p.1 i with
  | .inl _ => true
  | .inr _ => false

theorem complementSame (p : D.Transfer) (i : Fin b) (h : D.src p i=true) :
    D.owner (D.basis p i)=D.owner (D.evalMark p) := by
  unfold src at h
  unfold basis evalMark
  cases he : D.basisEquiv p.1 i with
  | inl j => exact D.owner_mark _ _
  | inr j => simp [he] at h

theorem complementNext (p : D.Transfer) (i : Fin b) (h : D.src p i=false) :
    D.owner (D.basis p i)=D.next (D.owner (D.evalMark p)) := by
  unfold src at h
  unfold basis evalMark
  cases he : D.basisEquiv p.1 i with
  | inl j => simp [he] at h
  | inr j => exact D.owner_mark _ _

theorem complementNotSelected (p : D.Transfer) (i : Fin b) (h : D.src p i=true)
    (w : Fin (D.d (D.owner p.1))) :
    D.basis p i≠D.mark (D.owner p.1) (D.sourceEquiv p.1 (.inr w)) := by
  unfold src at h
  unfold basis
  cases he : D.basisEquiv p.1 i with
  | inl j =>
    intro eq
    have eq' := eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective eq)).2
    have bad : (Sum.inl j : Fin (b-D.M (D.next (D.owner p.1)))⊕Fin (D.d (D.owner p.1)))=.inr w :=
      (D.sourceEquiv p.1).injective eq'
    cases bad
  | inr j => simp [he] at h

/-- The exact global pair labels and the actual support of each
cofactor column. Every support point has the same evaluation label. -/
def l (q : D.Pair) : Fin r := q.val.1
def u (q : D.Pair) : Fin r := q.val.2
def q0 (p : D.Transfer) : D.Pair := ⟨(D.source p,D.evalMark p),D.sourceSame p⟩
def qs (p : D.Transfer) (i : Fin b) : D.Pair :=
  if h:D.src p i=true then ⟨(D.basis p i,D.evalMark p),D.complementSame p i h⟩ else D.q0 p

theorem l_q0 (p : D.Transfer) : D.l (D.q0 p)=D.source p := rfl
theorem u_q0 (p : D.Transfer) : D.u (D.q0 p)=D.evalMark p := rfl
theorem l_qs (p : D.Transfer) (i : Fin b) (h : D.src p i=true) :
    D.l (D.qs p i)=D.basis p i := by simp [qs,h,l]
theorem u_qs (p : D.Transfer) (i : Fin b) (h : D.src p i=true) :
    D.u (D.qs p i)=D.evalMark p := by simp [qs,h,u]

theorem supportEval (p : D.Transfer) (q : D.Pair)
    (h : cofactorIndexSupport2039 D.src D.q0 D.qs q p) : D.u q=p.1 := by
  rcases h with h|⟨i,hi,h⟩
  · rw [h,D.u_q0];rfl
  · rw [h,D.u_qs p i hi];rfl

theorem source_groupMark (p : D.Transfer) :
    D.source p=D.groupMark (D.owner p.1) (D.groupPos p.1).1
      ((D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 p.2) := rfl

/-- Nonzero support within the same actual packet is exactly either the
one selected term or a true complement term, never another selected
coordinate. This is the key uniform local hypothesis of the original
main/earlier-tail/terminal-combination rate identities. -/
theorem supportSameGroup (p : D.Transfer) (q : D.Pair)
    (h : cofactorIndexSupport2039 D.src D.q0 D.qs q p)
    (sameGroup : D.group (D.l q)=D.group p.1) :
    ∃j:Fin (D.localK p.1+D.localQ p.1),
      D.groupMark (D.owner p.1) (D.groupPos p.1).1 j=D.l q ∧
      (j=(D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 p.2 ∨
        ∀w,j≠(D.partitions (D.owner p.1)).localPick (D.groupPos p.1).1 (D.groupPos p.1).2 w) := by
  obtain ⟨j,hj⟩ := D.sameGroup_position p.1 (D.l q) sameGroup
  refine ⟨j,hj,?_⟩
  rcases h with h|⟨i,hi,h⟩
  · left
    apply D.groupMark_inj (D.owner p.1) _
    rw [hj,h,D.l_q0,D.source_groupMark]
  · right
    intro w eq
    have contradictionEq : D.basis p i=D.mark (D.owner p.1) (D.sourceEquiv p.1 (.inr w)) := by
      rw [h,D.l_qs p i hi,eq] at hj
      rw [D.sourceEquiv_selected (⟨p.1,w⟩ : D.Transfer)]
      exact hj.symm
    exact D.complementNotSelected p i hi w contradictionEq

end
end OwnerSystem2039
#print axioms OwnerSystem2039.supportSameGroup
#print axioms OwnerSystem2039.group_mark
#print axioms OwnerSystem2039.localPos_mark_val
#print axioms OwnerSystem2039.sameGroup_position
#print axioms OwnerSystem2039.sourceSame
#print axioms OwnerSystem2039.sourceNotEval
#print axioms OwnerSystem2039.sourceEquiv_selected
#print axioms OwnerSystem2039.complementSame
#print axioms OwnerSystem2039.complementNext
#print axioms OwnerSystem2039.complementNotSelected
end RectangularH3.FA2039S
