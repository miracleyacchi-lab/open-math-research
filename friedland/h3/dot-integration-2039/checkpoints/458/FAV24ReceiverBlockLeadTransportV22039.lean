import FAV24GeneralPhysicalChart2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P : Type*} [Fintype Q] [Fintype P] [DecidableEq Q]

/- On one fixed literal actual baseline and cofactor-label system, a
receiver's physical block depends only on the true tag indicator and
its leading coefficients on actual cofactor support. This lemma avoids
unfolding two whole dependent physical-chart records at each row. -/
omit [Fintype P] in
theorem physicalReceiverBlockLeadTransport2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ)
    (L₁ L₂ : Fin a→Q→P→ℂ) (s : P→Fin r) (m : P→Fin b→Fin r)
    (src : P→Fin b→Bool) (q0 : P→Q) (qs : P→Fin b→Q)
    (dest₁ dest₂ : P→Fin a) (g : Fin a)
    (tag : ∀p,dest₁ p=g ↔ dest₂ p=g)
    (lead : ∀q p,cofactorIndexSupport2039 src q0 qs q p→L₁ g q p=L₂ g q p) :
    receiverBlock2039 (physicalMatrix2039 owner next l u Y Z L₁ s m src q0 qs)
      (physicalColumnOwner2039 owner next l dest₁) g =
    receiverBlock2039 (physicalMatrix2039 owner next l u Y Z L₂ s m src q0 qs)
      (physicalColumnOwner2039 owner next l dest₂) g := by
  classical
  ext row col
  rcases col with col|p
  · rcases col with col|q
    · rcases col with ⟨z,arm⟩
      rcases arm with arm|arm <;> rfl
    · rfl
  · change (if dest₁ p=g then
      ∑q,L₁ g q p*Y (l q) row.1*Z (u q) row.2*cofactorW2039 Y s m src q0 qs q p else 0)=
      if dest₂ p=g then
      ∑q,L₂ g q p*Y (l q) row.1*Z (u q) row.2*cofactorW2039 Y s m src q0 qs q p else 0
    by_cases h:dest₁ p=g
    · rw [if_pos h,if_pos ((tag p).mp h)]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hs:cofactorIndexSupport2039 src q0 qs q p
      · rw [lead q p hs]
      · have hz : cofactorW2039 Y s m src q0 qs q p=0 := by
          by_contra h'
          exact hs (cofactor_actual_support2039 Y s m src q0 qs q p h')
        rw [hz]
        simp
    · rw [if_neg h,if_neg (fun h'=>h ((tag p).mpr h'))]

#print axioms physicalReceiverBlockLeadTransport2039
end
end RectangularH3.FA2039S
