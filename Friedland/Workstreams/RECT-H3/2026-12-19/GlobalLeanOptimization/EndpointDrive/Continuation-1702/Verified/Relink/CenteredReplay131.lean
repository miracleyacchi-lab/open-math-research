import CenteredBook130

/-! Link every scalar descriptor to a checked ticket in its own reverse
step. The literal evaluation is preserved by the linked packet. -/
namespace RectangularH3.Centered.Bank
open Packet Matrix
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a}
variable (B : Bank C g c) (T : B.Instructions) (valid : B.Valid T)

theorem fulfill (q : B.Occ T) :
    ∃ t : Ticket (B.receiver T valid)
      (C.roster.block (B.idx q.1.succ)) (C.roster.block (B.idx q.1.castSucc))
      (B.anchors T valid q.1 q.2.1) q.2.2,
      t.tag = (B.read T q).tag ∧
      ∀ hq : (B.read T q).derivative.isSome, t.uses (B.embedder T ⟨q,hq⟩) := by
  classical
  let z := B.read T q
  let P := C.packet (B.idx q.1.succ)
  by_cases hn : z.derivative = none
  · have hx : (B.anchors T valid q.1 q.2.1) q.2.2 = z.eval := by
      change z.derivative.elim z.eval (P.selected z.eval) = _
      rw [hn]
      rfl
    have hk : (B.receiver T valid).hasKey
        (.inl (P.D ((B.anchors T valid q.1 q.2.1) q.2.2)),
         .inl (P.D ((B.anchors T valid q.1 q.2.1) q.2.2))) := by
      rw [hx]
      exact B.key T valid (.inl (P.D z.eval))
    refine ⟨.ordinary hk,congrArg P.D hx,?_⟩
    intro ht
    change z.derivative.isSome at ht
    simp [hn] at ht
  have hSome : z.derivative.isSome := by cases eq : z.derivative with
    | none => exact (hn eq).elim
    | some j => rfl
  obtain ⟨j,he⟩ := Option.isSome_iff_exists.mp hSome
  let l : B.Active T := ⟨q,by change z.derivative.isSome; simp [he]⟩
  have hj : B.index T l = j := by
    have hi := B.index_eq T l
    change z.derivative = some _ at hi
    exact Option.some.inj (hi.symm.trans he)
  have hi : P.selected z.eval j = (B.anchors T valid q.1 q.2.1) q.2.2 := by
    change _ = z.derivative.elim z.eval (P.selected z.eval)
    rw [he]
    rfl
  have hal (l : Fin (T q.1 q.2.1).length) :
      (B.anchors T valid q.1 q.2.1) l = z.eval ∨
      (B.anchors T valid q.1 q.2.1) l ∈ Set.range (P.selected z.eval) := by
    let w := B.read T ⟨q.1,q.2.1,l⟩
    have hal := valid.coherent q.1 q.2.1 z (List.get_mem _ _) w (List.get_mem _ _) (by
      simp [he])
    change z.eval = w.eval at hal
    change w.anchor = z.eval ∨ w.anchor ∈ Set.range (P.selected z.eval)
    unfold Row.anchor
    cases wh : w.derivative with
    | none => exact .inl hal.symm
    | some k => exact .inr ⟨k,congrArg (fun e => P.selected e k) hal⟩
  let R := B.receiver T valid
  have color : P.selectedColor z.eval j = g := valid.assigned q.1 q.2.1 z (List.get_mem _ _) j he
  have hh : R.packet (B.embedder T l) = (P.charge z.eval j).retarget color := by
    change B.prototype T valid ((B.embedder T).symm (B.embedder T l)) = _
    rw [Equiv.symm_apply_apply]
    let F (i : Fin (C.diff (B.idx q.1.succ))) (e : z.derivative = some i) :=
      (P.charge z.eval i).retarget (valid.assigned q.1 q.2.1 z (List.get_mem _ _) i e)
    change F (B.index T l) (B.index_eq T l) = F j he
    have eq (i : Fin (C.diff (B.idx q.1.succ))) (e : z.derivative = some i) (h : i = j) :
      F i e = F j he := by cases h; rfl
    exact eq _ (B.index_eq T l) hj
  obtain ⟨H,hH⟩ := P.corrected z.eval j color _ _ hi hal R _ hh
  have eq : ∃ t : Ticket R P.D P.U (B.anchors T valid q.1 q.2.1) q.2.2,
      t.tag = z.tag ∧
      ∀ hq : z.derivative.isSome, t.uses (B.embedder T ⟨q,hq⟩) := by
    refine ⟨.charge H,?_,?_⟩
    · change (R.packet H.h).i = _
      rw [hH,hh]
      rfl
    · intro hq
      exact hH
  have hn : ∀ k : Fin a, C.next (B.idx q.1.succ) = k →
      ∃ t : Ticket R P.D (C.roster.block k)
        (B.anchors T valid q.1 q.2.1) q.2.2,
        t.tag = z.tag ∧
        ∀ hq : z.derivative.isSome, t.uses (B.embedder T ⟨q,hq⟩) := by
    intro k he; subst k; exact eq
  exact hn _ (B.next q.1)

def live (q : B.Occ T) : Ticket (B.receiver T valid)
    (C.roster.block (B.idx q.1.succ)) (C.roster.block (B.idx q.1.castSucc))
    (B.anchors T valid q.1 q.2.1) q.2.2 := (B.fulfill T valid q).choose

theorem live_tag (q : B.Occ T) : (B.live T valid q).tag = (B.read T q).tag :=
  ((B.fulfill T valid q).choose_spec).1

theorem live_uses (q : B.Active T) : (B.live T valid q.val).uses (B.embedder T q) :=
  ((B.fulfill T valid q.val).choose_spec).2 q.property

#print axioms fulfill
end
end RectangularH3.Centered.Bank
