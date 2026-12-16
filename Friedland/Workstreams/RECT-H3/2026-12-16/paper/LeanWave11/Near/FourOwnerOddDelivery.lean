import FourOwnerOddGate

namespace RectangularH3.FourOwner
noncomputable section

/-! Exact routing alternatives for each original receiver. The injections
come from the true donor label sets; the theorem does not assert that the
corresponding tangent vectors are jointly independent. -/

theorem odd_receiver_delivered {a b c r : ℕ} (P : OddGate a b c r) (g : Fin a) :
    (∃ i : Fin P.l,
      g=oddSlot P.ownerSlots (finRotate P.l i) 0 ∧
      max 0 (oddExcess P.ownerSlots P.m g)=(P.m:ℤ)+P.l ∧
      (∀ j : Fin P.m, firstColor P.ownerSlots i (.inr j)=some g) ∧
      (∀ j : Fin P.l,
        secondColor (m:=P.m) (p:=P.p) P.ownerSlots i (.inl j)=some g)) ∨
    (∃ i : Fin P.l,
      g=oddSlot P.ownerSlots i 1 ∧
      max 0 (oddExcess P.ownerSlots P.m g)=(P.p:ℤ) ∧
      (∀ j : Fin P.p,
        secondColor (m:=P.m) (p:=P.p) P.ownerSlots i (.inr (.inl j))=some g)) ∨
    max 0 (oddExcess P.ownerSlots P.m g)=0 := by
  classical
  have H := oddExcess_classify P.ownerSlots P.l_ge (show 0≤(P.m:ℤ) by positivity) g
  dsimp only at H
  by_cases hg : Low P.ownerSlots g
  · left
    obtain ⟨j,hj⟩ := hg
    let i := (finRotate P.l).symm j
    have hi : g=oddSlot P.ownerSlots (finRotate P.l i) 0 := by
      rw [show finRotate P.l i=j from Equiv.apply_symm_apply _ _]
      exact hj
    rw [if_pos (show Low P.ownerSlots g from ⟨j,hj⟩)] at H
    refine ⟨i,hi,H,?_,?_⟩
    · intro q
      exact congrArg some hi.symm
    · intro q
      exact congrArg some hi.symm
  · right
    rw [if_neg hg] at H
    by_cases hprev : Low P.ownerSlots ((finRotate a).symm g)
    · left
      obtain ⟨i,hi⟩ := (low_rotate_iff P.ownerSlots g).1 hprev
      rw [if_pos hprev,← P.charge_second] at H
      refine ⟨i,hi,H,?_⟩
      intro q
      exact congrArg some hi.symm
    · exact Or.inr (by rwa [if_neg hprev] at H)

#print axioms odd_receiver_delivered
end
end RectangularH3.FourOwner
