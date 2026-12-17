import EarlyPurePlanCompletion100
import ThirdActualWidthLists103

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open Packet Matrix

noncomputable section

/-- Extend the actual pure-route occupied slots by fresh ordinary
exterior labels, then apply the fixed-middle cyclic ambient rank theorem.
Only the precise original row provenance of occupied tickets is required;
no numerical rank, full row, source-list or filler hypothesis is added. -/
theorem grid_of_actual_width_pure_plan103 {a b c r : ℕ} {J : Type} [Fintype J]
    (ha : 3 ≤ a) (M : Fin a → ℕ) (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (d : Fin a → J) (Q : J → Fin a → ℕ) (w : J → ℕ)
    (plan : PurePlans98 d M Q w (fun i g => i ≠ g ∧ finRotate a i ≠ g))
    (bm : ∀ g, M g ≤ b)
    (ct : ∀ g, M g + M ((finRotate a).symm g) < c)
    (full : ∀ g, b ≤ M g + M ((finRotate a).symm g))
    (hsize : ∀ g j (p : (plan j).Packet), (plan j).dst p = g →
      (plan j).sz p ≤ c-(M g+M ((finRotate a).symm g)))
    (hK : ∀ g, (∑ j, (w j+1)*
      ((Q j g+(c-(M g+M ((finRotate a).symm g)))-1)/(c-(M g+M ((finRotate a).symm g))))) ≤ b-M g)
    (hX : ∀ g, (((b-M g)*(c-(M g+M ((finRotate a).symm g))) : ℕ) : ℤ) -
      (((∑ i, M i)-M g-M ((finRotate a).symm g) : ℕ) : ℤ) ≤
        ∑ j, (w j*Q j g : ℕ))
    (center : Fin r → ℂ) (order : Fin r → ℕ) (hord : Function.Injective order)
    (velocity : ListOf r a)
    (origin : ∀ (z : ListOf r c) g (u : PureTickets98 (Q:=Q) (w:=w) g),
      rawSlotMiddle98 plan roster.toEmbedding g u = rawSlotEvaluation98 plan roster.toEmbedding g u ∨
      box (axis g) (fixedMomentMiddle98 r b (rawSlotMiddle98 plan roster.toEmbedding g u))
        (z (rawSlotEvaluation98 plan roster.toEmbedding g u)) ∈
        coreSpace (cyclicPivotFirst97 roster) (fixedMomentMiddle98 r b) z
          (cyclicPivotFull97 roster (finRotate a)) center order velocity) :
    GridSpan a b c r := by
  classical
  let A := classAllocation96 d M Q (fun j => (plan j).route)
  have hlegal (u : Σ g : Fin a, Σ j : J, Fin (Q j g)) :
      (A u).1 ≠ u.1 ∧ finRotate a (A u).1 ≠ u.1 := (plan u.2.1).legal ⟨u.1,u.2.2⟩
  let E (g : Fin a) := c-(M g+M ((finRotate a).symm g))
  let K (g : Fin a) := b-M g
  have he (g : Fin a) : 0<E g := Nat.sub_pos_of_lt (ct g)
  have localProof (g : Fin a) :
      ∃ (mid : Fin (E g) × Fin (K g) → Fin r) (ev : Fin (E g) × Fin (K g) → Fin r),
      (∀ h, Function.Injective (fun j => mid (h,j))) ∧
      (∀ i q, cyclicPivotLabel97 roster g i ≠ mid q) ∧
      (∀ i q, cyclicThirdLabel97 roster (finRotate a) g i ≠ ev q) ∧
      (∀ i j, ev i=ev j → i.1=j.1) ∧
      ∀ (z : ListOf r c) q, mid q=ev q ∨
        box (axis g) (fixedMomentMiddle98 r b (mid q)) (z (ev q)) ∈
          coreSpace (cyclicPivotFirst97 roster) (fixedMomentMiddle98 r b) z
            (cyclicPivotFull97 roster (finRotate a)) center order velocity := by
    obtain ⟨part,eval,cap,hpart,hev,hmem,halign⟩ :=
      pure_actual_width_slot_lists103 plan roster.toEmbedding g (he g) (hsize g) (K g) (hK g)
    obtain ⟨filler⟩ := third_gap_original_completion98 ha M Q w A.toEmbedding hlegal
      g (he g) (R := ∑ i, M i) rfl (hK g) (hX g)
    let Ld (z : Fin (E g)) := occupiedLoad99 (Q:=Q) (w:=w) g (he g) z
    let fill : (Σ z, Fin (K g - Ld z)) ↪ Fin r :=
      ⟨fun u => roster (filler u).val.val, by
        intro u v hh
        apply filler.injective
        apply Subtype.ext
        apply Subtype.ext
        exact roster.injective hh⟩
    have freshEval (u : Σ z, Fin (K g - Ld z)) (v : Σ z, Fin (Ld z)) : fill u ≠ eval v := by
      intro hh
      have hh' := hh.trans (hev v.1 v.2)
      let ticket := (occupiedTicket99 g (he g) v.1 v.2).val
      have hraw : (filler u).val.val = A ⟨g,ticket.1,ticket.2.1⟩ := by
        apply roster.injective
        exact hh' 
      have h₁ : ∃ t, actualExteriorEvaluations98 M Q A.toEmbedding hlegal g (cyclic_prev_ne98 ha g) t =
          (filler u).val :=
        ⟨⟨ticket.1,ticket.2.1⟩,Subtype.ext hraw.symm⟩
      exact (filler u).property h₁
    let split (s : Fin (E g)) : Fin (K g) ≃ Fin (Ld s) ⊕ Fin (K g-Ld s) :=
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (cap s)))).symm
    let mid (q : Fin (E g) × Fin (K g)) :=
      Sum.elim (part q.1) (fun j => fill ⟨q.1,j⟩) (split q.1 q.2)
    let ev (q : Fin (E g) × Fin (K g)) :=
      Sum.elim (fun j => eval ⟨q.1,j⟩) (fun j => fill ⟨q.1,j⟩) (split q.1 q.2)
    have headEq (i : Fin (M g+M ((finRotate a).symm g))) :
        cyclicThirdLabel97 roster (finRotate a) g i =
          roster (receiverBlocked98 M g (cyclic_prev_ne98 ha g) (finSumFinEquiv.symm i)) := by
      unfold cyclicThirdLabel97
      cases (finSumFinEquiv (m:=M g) (n:=M ((finRotate a).symm g))).symm i <;> rfl
    have evalNotHead (i : Fin (M g+M ((finRotate a).symm g))) (v : Σ s, Fin (Ld s)) :
        cyclicThirdLabel97 roster (finRotate a) g i ≠ eval v := by
      intro h
      let t := (occupiedTicket99 g (he g) v.1 v.2).val
      have leg := hlegal ⟨g,t.1,t.2.1⟩
      let p := (finSumFinEquiv (m:=M g) (n:=M ((finRotate a).symm g))).symm i
      have hh : receiverBlocked98 M g (cyclic_prev_ne98 ha g) p = A ⟨g,t.1,t.2.1⟩ := by
        apply roster.injective
        exact (headEq i).symm.trans (h.trans (hev v.1 v.2))
      change (Sum.elim (fun j => (⟨g,j⟩ : Σ h, Fin (M h)))
        (fun j => (⟨(finRotate a).symm g,j⟩ : Σ h, Fin (M h))) p) = A ⟨g,t.1,t.2.1⟩ at hh
      generalize p = q at hh
      cases q with
      | inl j => exact leg.1 (congrArg Sigma.fst hh).symm
      | inr j =>
        apply leg.2
        rw [← congrArg Sigma.fst hh]
        exact (finRotate a).apply_symm_apply g
    have fillNotHead (i : Fin (M g+M ((finRotate a).symm g)))
        (v : Σ s, Fin (K g-Ld s)) : cyclicThirdLabel97 roster (finRotate a) g i ≠ fill v := by
      intro h
      let p := (finSumFinEquiv (m:=M g) (n:=M ((finRotate a).symm g))).symm i
      apply (filler v).val.property
      refine ⟨p,?_⟩
      apply roster.injective
      exact (headEq i).symm.trans h
    have evalNotOwn (i : Fin (M g)) (v : Σ s, Fin (Ld s)) :
        cyclicPivotLabel97 roster g i ≠ eval v :=
      by simpa only [cyclicThirdLabel97,Equiv.symm_apply_apply,Sum.elim_inl] using
        evalNotHead (finSumFinEquiv (.inl i)) v
    have fillNotOwn (i : Fin (M g)) (v : Σ s, Fin (K g-Ld s)) :
        cyclicPivotLabel97 roster g i ≠ fill v :=
      by simpa only [cyclicThirdLabel97,Equiv.symm_apply_apply,Sum.elim_inl] using
        fillNotHead (finSumFinEquiv (.inl i)) v
    refine ⟨mid,ev,?_,?_,?_,?_,?_⟩
    · intro s i j h
      apply (split s).injective
      change Sum.elim (part s) (fun j => fill ⟨s,j⟩) (split s i) =
        Sum.elim (part s) (fun j => fill ⟨s,j⟩) (split s j) at h
      generalize split s i = l at *
      generalize split s j = k at *
      rcases l with l|l <;> rcases k with k|k
      · exact congrArg Sum.inl ((part s).injective h)
      · obtain ⟨v,hv⟩ := hmem s l
        exact (freshEval ⟨s,k⟩ v (h.symm.trans hv.symm)).elim
      · obtain ⟨v,hv⟩ := hmem s k
        exact (freshEval ⟨s,l⟩ v (h.trans hv.symm)).elim
      · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp (fill.injective h)).2)
    · rintro i ⟨s,j⟩ h
      change _ = Sum.elim (part s) (fun x => fill ⟨s,x⟩) (split s j) at h
      generalize split s j = u at h
      rcases u with k|k
      · obtain ⟨v,hv⟩ := hmem s k
        exact evalNotOwn i v (h.trans hv.symm)
      · exact fillNotOwn i ⟨s,k⟩ h
    · rintro i ⟨s,j⟩ h
      change _ = Sum.elim (fun x => eval ⟨s,x⟩) (fun x => fill ⟨s,x⟩) (split s j) at h
      generalize split s j = u at h
      rcases u with k|k
      · exact evalNotHead i ⟨s,k⟩ h
      · exact fillNotHead i ⟨s,k⟩ h
    · rintro ⟨s,i⟩ ⟨s',j⟩ h
      change Sum.elim (fun x => eval ⟨s,x⟩) (fun x => fill ⟨s,x⟩) (split s i) =
        Sum.elim (fun x => eval ⟨s',x⟩) (fun x => fill ⟨s',x⟩) (split s' j) at h
      generalize split s i = l at h
      generalize split s' j = k at h
      rcases l with l|l <;> rcases k with k|k
      · exact halign ⟨s,l⟩ ⟨s',k⟩ h
      · exact (freshEval ⟨s',k⟩ ⟨s,l⟩ h.symm).elim
      · exact (freshEval ⟨s,l⟩ ⟨s',k⟩ h).elim
      · exact congrArg Sigma.fst (fill.injective h)
    · rintro z ⟨s,j⟩
      change Sum.elim (part s) (fun x => fill ⟨s,x⟩) (split s j) =
          Sum.elim (fun x => eval ⟨s,x⟩) (fun x => fill ⟨s,x⟩) (split s j) ∨
        box _ (fixedMomentMiddle98 r b (Sum.elim (part s) (fun x => fill ⟨s,x⟩) (split s j)))
          (z (Sum.elim (fun x => eval ⟨s,x⟩) (fun x => fill ⟨s,x⟩) (split s j))) ∈ _
      generalize split s j = u
      rcases u with k|k
      · rw [Sum.elim_inl,Sum.elim_inl,hpart,hev]
        exact origin z g (occupiedTicket99 g (he g) s k).val
      · exact Or.inl rfl
  choose mid ev hmid hmidExt hevExt halign hOrigin using localProof
  have hnf (g : Fin a) : finRotate a g ≠ g := by
    intro h
    exact cyclic_prev_ne98 ha g (((finRotate a).symm_apply_eq).2 h.symm)
  exact grid_of_pure_cyclic_ambient98 M roster (finRotate a) hnf bm (fun g => (ct g).le) full
    center order hord velocity mid ev hmid hmidExt hevExt halign (fun z g q => hOrigin g z q)

#print axioms grid_of_actual_width_pure_plan103
end
end RectangularH3.EarlyTransport46

