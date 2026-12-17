import CenteredReplay131
import Mathlib.Algebra.BigOperators.Fin

/-! Stream a numeric schedule through the verified reverse conditioning.
The state retains the exact original tags, not an aggregate load alone. -/
namespace RectangularH3.Centered.Bank
open Packet Matrix
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a}
variable (B : Bank C g c) (T : B.Instructions) (h : B.Valid T)

def loads (p : Fin (B.depth+1)) (k : Fin B.e) : ℕ :=
  ∑ j : Fin p.val, (T (j.castLE (by omega)) k).length

theorem loads_step (j : Fin B.depth) (k : Fin B.e) :
    B.loads T j.succ k = B.loads T j.castSucc k + (T j k).length := by
  let f : Fin (j.val+1) → ℕ := fun i => (T (i.castLE j.isLt) k).length
  change (∑ i, f i) = B.loads T j.castSucc k + (T j k).length
  rw [Fin.sum_univ_castSucc f]; rfl

include h in
theorem loads_le (p : Fin (B.depth+1)) (k : Fin B.e) :
    B.loads T p k ≤ B.k := by
  rw [←h.count k]
  unfold loads
  let e : Fin p.val ↪ Fin B.depth := Fin.castLEEmb (by omega)
  change (∑ j, (T (e j) k).length) ≤ ∑ j, (T j k).length
  rw [← Finset.sum_map Finset.univ e (fun j => (T j k).length)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

structure Status (j : Fin (B.depth+1)) where
  frozen : Fin r → Prop
  fixed : ∀ i, frozen (C.roster.block (B.idx j) i)
  prior : ∀ l, frozen l →
    l ∈ Set.range B.own ∨ ∃ i : Fin (B.depth+1), i ≤ j ∧ l ∈ Set.range (C.roster.block (B.idx i))
  p : Fin B.e → ℕ
  cnt : ∀ slot, p slot = B.loads T j slot
  tag : ∀ slot, Fin (p slot) → Fin r
  described : ∀ slot l, ∃ (q : B.Occ T),
    q.1.val < j.val ∧ q.2.1 = slot ∧ tag slot l = (B.read T q).tag
  paid : Fin (B.receiver T h).p → Prop
  settled : ∀ (q : B.Active T), q.val.1.val < j.val → paid (B.embedder T q)

def Status.table {j : Fin (B.depth+1)} (S : Status B T h j) :
    Table (B.receiver T h) B.e :=
  ⟨C.roster.n (B.idx j),C.roster.block (B.idx j),S.frozen,S.fixed,S.p,S.tag,S.paid⟩

def initialStatus : Status B T h B.zero :=
  ⟨(initial (B.receiver T h) B.e B.own B.incoming).frozen,
    (initial (B.receiver T h) B.e B.own B.incoming).fixed,
    (fun l hl => hl.imp_right fun hu => ⟨B.zero,le_rfl,hu⟩),
    (fun _ => 0),(fun k => by
      change 0 = ∑ j : Fin 0, (T (j.castLE (Nat.zero_le _)) k).length
      simp),
    (fun _ => Fin.elim0),(fun _ l => Fin.elim0 l), (fun _ => False),
    (fun q hq => by change q.val.1.val < 0 at hq; omega)⟩

def process (j : Fin B.depth) (S : Status B T h j.castSucc) : Step S.table B.k where
  m := C.roster.n (B.idx j.succ)
  D := C.roster.block (B.idx j.succ)
  fresh := by
    intro i hi
    rcases S.prior _ hi with ⟨l,e⟩ | ⟨z,hz,l,e⟩
    · exact (C.roster.disjoint _ _ (B.exclude _) i l e.symm)
    have hn : B.idx j.succ ≠ B.idx z := by
      intro eq
      have he := B.idx.injective eq
      have hlt : z.val ≤ j.val := hz
      have hx : j.val+1 = z.val := congrArg Fin.val he
      omega
    exact (C.roster.disjoint _ _ hn i l e.symm)
  n := fun slot => (T j slot).length
  A := B.anchors T h j
  T := fun slot i => B.live T h ⟨j,slot,i⟩
  width := C.width g (B.idx j.castSucc)
  cap := fun slot => by
    change S.p slot + (T j slot).length ≤ _
    rw [S.cnt,←B.loads_step]
    exact B.loads_le T h _ _
  mb := C.size _

def advance (j : Fin B.depth) (S : Status B T h j.castSucc) : Status B T h j.succ := by
  let N := (B.process T h j S).next
  refine ⟨N.frozen,N.fixed,?_,N.p,?_,N.tag,?_,N.paid,?_⟩
  · intro l hl
    rcases hl with hh | hd
    · rcases S.prior _ hh with own | ⟨i,hi,hh⟩
      · exact .inl own
      exact .inr ⟨i,hi.trans (show j.val ≤ j.val+1 from Nat.le_succ _),hh⟩
    exact .inr ⟨j.succ,le_rfl,hd⟩
  · intro k
    change S.p k + (T j k).length = _
    rw [S.cnt,B.loads_step]
  · intro k l
    let v := finSumFinEquiv.symm l
    have eq : N.tag k l = Sum.elim (S.tag k)
        (fun x => (B.live T h ⟨j,k,x⟩).tag) v := rfl
    rw [eq]
    cases v with
    | inl v =>
      obtain ⟨q,hq,hs,e⟩ := S.described k v
      exact ⟨q,by change q.1.val < j.val+1; have hq' : q.1.val < j.val := hq; omega,hs,e⟩
    | inr v => exact ⟨⟨j,k,v⟩,by simp, rfl,B.live_tag T h _⟩
  · intro q hq
    change q.val.1.val < j.val+1 at hq
    by_cases hp : q.val.1.val < j.val
    · exact .inl (S.settled q hp)
    have he : q.val.1 = j := Fin.ext (by omega)
    have hr : (B.live T h q.val).uses (B.embedder T q) := B.live_uses T h q
    rcases q with ⟨⟨j',slot,l⟩,hv⟩
    dsimp only at he
    subst j'
    exact .inr ⟨slot,l,hr⟩

theorem advance_table (j : Fin B.depth) (S : Status B T h j.castSucc) :
    (B.advance T h j S).table = (B.process T h j S).next := rfl

def TraceAt (j : Fin (B.depth+1)) :=
  {S : Status B T h j // Reach B.k (initial (B.receiver T h) B.e B.own B.incoming) S.table}

def traced (j : Fin (B.depth+1)) : B.TraceAt T h j := by
  induction j using Fin.induction with
  | zero => exact ⟨B.initialStatus T h,.nil⟩
  | succ j prior => exact ⟨B.advance T h j prior.val,.add prior.property (B.process T h j prior.val)⟩

/-- Extract the finite plans accepted by the 107 theorem, without
computing any determinant of a numeric or symbolic matrix. -/
def plan : Plan (B.receiver T h) := by
  classical
  let state := B.traced T h (Fin.last B.depth)
  refine ⟨_,_,B.t,B.own,B.incoming,?_, C.size _,C.size _,C.width _ _,B.head,B.ct,?_,?_,
    state.val.table,state.property,?_,?_,?_,?_⟩
  · exact C.roster.disjoint _ _ (B.exclude B.zero).symm
  · intro i j
    exact B.key T h (.inr (.inl (i,j)))
  · intro l
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective l
    change (∀ j, (B.receiver T h).hasKey (.inr j,.inl (Sum.elim B.own B.incoming
      (finSumFinEquiv.symm (finSumFinEquiv i))))) ∨
      ∀ j, (B.receiver T h).hasKey (.inl (B.incoming j),.inl (Sum.elim B.own B.incoming
      (finSumFinEquiv.symm (finSumFinEquiv i))))
    rw [Equiv.symm_apply_apply]
    cases i with
    | inl i => exact .inl fun j => B.key T h (.inr (.inr (.inl (i,j))))
    | inr i => exact .inr fun j => B.key T h (.inr (.inr (.inr (i,j))))
  · intro p
    obtain ⟨q,rfl⟩ := (B.embedder T).surjective p
    exact state.val.settled q q.val.1.isLt
  · intro k
    apply finCongr
    change B.k = state.val.p k
    calc
      _ = ∑ j, (T j k).length := (h.count k).symm
      _ = B.loads T (Fin.last B.depth) k := rfl
      _ = _ := (state.val.cnt k).symm
  · intro l slot i
    obtain ⟨q,_,_,eq⟩ := state.val.described slot i
    change B.head l ≠ state.val.tag slot i
    rw [eq]
    obtain ⟨l,rfl⟩ := finSumFinEquiv.surjective l
    change Sum.elim B.own B.incoming (finSumFinEquiv.symm (finSumFinEquiv l)) ≠ _
    rw [Equiv.symm_apply_apply]
    cases l with
    | inl l => exact C.roster.disjoint _ _ (B.exclude q.1.succ).symm _ _
    | inr l =>
      apply C.roster.disjoint
      intro e
      have he := congrArg Fin.val (B.idx.injective e)
      change 0 = q.1.val+1 at he
      omega
  intro slot l slot' l' he
  obtain ⟨q,_,qslot,eq⟩ := state.val.described slot l
  obtain ⟨q',_,qslot',eq'⟩ := state.val.described slot' l'
  change state.val.tag slot l = state.val.tag slot' l' at he
  rw [eq,eq'] at he
  have hx : q.1 = q'.1 := by
    by_contra hp
    exact C.roster.disjoint _ _
      (fun h => hp (Fin.succ_injective _ (B.idx.injective h))) _ _ he
  rcases q with ⟨j,k,i⟩
  rcases q' with ⟨j',k',i'⟩
  dsimp only at hx
  subst j'
  change k = slot at qslot
  change k' = slot' at qslot'
  rw [←qslot,←qslot']
  exact h.repeated j k k' _ (List.get_mem _ _) _ (List.get_mem _ _)
    ((C.roster.block _).injective he)

theorem grid_of_slot_books (B : ∀ g, Bank C g c) (T : ∀ g, (B g).Instructions)
    (h : ∀ g, (B g).Valid (T g)) : GridSpan a b c r :=
  grid_of_finite_plans C.scheme.motion (fun g => (B g).receiver (T g) (h g))
    (fun g => (B g).plan (T g) (h g))

#print axioms plan
#print axioms grid_of_slot_books
end
end RectangularH3.Centered.Bank
