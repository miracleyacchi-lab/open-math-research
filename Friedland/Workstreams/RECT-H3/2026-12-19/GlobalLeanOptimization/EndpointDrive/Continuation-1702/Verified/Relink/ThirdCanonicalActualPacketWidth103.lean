import EarlyCanonicalPurePhysical101
import ThirdActualWidthCompletion103

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open Packet Matrix Centered.AmbientCharge

noncomputable section

/-- Pure cyclic packet geometry, with every true occupied product derived
from its physical packet, its complete projected kernel, and fixed moment
factors. No row-origin, chart or spanning condition is assumed. -/
theorem grid_of_actual_width_canonical_plan103 {a b c r : ℕ} {J : Type} [Fintype J]
    (ha : 3 ≤ a) (M : Fin a → ℕ) (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (d : Fin a → J) (Q : J → Fin a → ℕ) (w : J → ℕ)
    (plan : PurePlans98 d M Q w (fun i g => i ≠ g ∧ finRotate a i ≠ g))
    (bm : ∀ g, M g ≤ b)
    (ct : ∀ g, M g + M ((finRotate a).symm g) < c)
    (full : ∀ g, b ≤ M g + M ((finRotate a).symm g))
    (hClass : ∀ i, b-M (finRotate a i)+w (d i)=M i)
    (hsize : ∀ g j (p : (plan j).Packet), (plan j).dst p = g →
      (plan j).sz p ≤ c-(M g+M ((finRotate a).symm g)))
    (hK : ∀ g, (∑ j, (w j+1)*
      ((Q j g+(c-(M g+M ((finRotate a).symm g)))-1)/(c-(M g+M ((finRotate a).symm g))))) ≤ b-M g)
    (hX : ∀ g, (((b-M g)*(c-(M g+M ((finRotate a).symm g))) : ℕ) : ℤ) -
      (((∑ i, M i)-M g-M ((finRotate a).symm g) : ℕ) : ℤ) ≤
        ∑ j, (w j*Q j g : ℕ))
    : GridSpan a b c r := by
  classical
  apply grid_of_actual_width_pure_plan103 ha M roster d Q w plan bm ct full hsize hK hX
    (rawPacketCenter98 plan roster) (rawPacketOrder98 plan roster)
    (raw_packet_order_injective98 plan roster) (rawPacketDirection98 plan roster)
  intro z g u
  obtain ⟨j,i,k⟩ := u
  cases k using Fin.cases with
  | zero => exact Or.inl (raw_ticket_ordinary100 plan roster.toEmbedding g j i)
  | succ k =>
    apply Or.inr
    let next := finRotate a
    let f := cyclicPivotFull97 roster next
    let x := cyclicPivotFirst97 roster
    let s := fun i => M (next i)
    let own := fun i => cyclicPivotLabel97 roster (next i)
    let μ := fun l : Fin r => (l.val : ℂ)
    have hμ : Function.Injective μ := fun _ _ he => Fin.ext (Nat.cast_injective he)
    have hNF (i : Fin a) : next i ≠ i := by
      intro hh
      apply cyclic_prev_ne98 ha i
      exact next.symm_apply_eq.mpr hh.symm
    have hdisj (i : Fin a) (k : Fin (s i)) (l : Fin (M i)) : own i k ≠ roster ⟨i,l⟩ := by
      intro he
      change roster ⟨next i,k⟩ = roster ⟨i,l⟩ at he
      exact hNF i (congrArg Sigma.fst (roster.injective he))
    have hFirst (i : Fin a) (l : Fin (M i)) : x (roster ⟨i,l⟩) = Pi.single i 1 := by
      change Pi.single (roster.symm (roster ⟨i,l⟩)).1 1 = _
      rw [roster.symm_apply_apply]
    have hFull (i : Fin a) (l : Fin (M i)) : f (roster ⟨i,l⟩) = Pi.single (next i) 1 := by
      change Pi.single (next (roster.symm (roster ⟨i,l⟩)).1) 1 = _
      rw [roster.symm_apply_apply]
    choose F hF using (fun i => moment_quotient_split97 μ hμ (own i) (bm (next i)))
    have hrow := positive_ticket_origin99 plan roster x z f s own μ hμ (fun i => bm (next i))
      F hF hClass hdisj
      (fun i l l' => (hFirst i l).trans (hFirst i l').symm)
      (fun i l l' => (hFull i l).trans (hFull i l').symm)
      (fun i l k => (hFirst (next i) l).trans (hFull i k).symm) g j i k
    have hAxis : Pi.single g (1 : ℂ) = axis g := by
      funext q
      simp [Pi.single_apply,axis,eq_comm]
    rw [hAxis] at hrow
    exact hrow



#print axioms grid_of_actual_width_canonical_plan103
end
end RectangularH3.EarlyTransport46
