import ThirdFourNaturalOwners102
import ThirdShortShiftPlan103
import ThirdActualWidthCompletion103
import EarlyPositiveTicketOrigin99
import EarlyTicketLadderOrigin100

-- The a=5 row-origin proof is specialized before the canonical-closure import.
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open Packet Matrix Centered.AmbientCharge

theorem a5_width_canonical_origin_1015 {b c r : ℕ} {J : Type} [Fintype J]
    (ha : 3 ≤ 5) (M : Fin 5 → ℕ) (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (d : Fin 5 → J) (Q : J → Fin 5 → ℕ) (w : J → ℕ)
    (plan : PurePlans98 d M Q w (fun i g => i ≠ g ∧ finRotate 5 i ≠ g))
    (bm : ∀ g, M g ≤ b)
    (ct : ∀ g, M g + M ((finRotate 5).symm g) < c)
    (full : ∀ g, b ≤ M g + M ((finRotate 5).symm g))
    (hClass : ∀ i, b-M (finRotate 5 i)+w (d i)=M i)
    (hsize : ∀ g j (p : (plan j).Packet), (plan j).dst p = g →
      (plan j).sz p ≤ c-(M g+M ((finRotate 5).symm g)))
    (hK : ∀ g, (∑ j, (w j+1)*
      ((Q j g+(c-(M g+M ((finRotate 5).symm g)))-1)/(c-(M g+M ((finRotate 5).symm g))))) ≤ b-M g)
    (hX : ∀ g, (((b-M g)*(c-(M g+M ((finRotate 5).symm g))) : ℕ) : ℤ) -
      (((∑ i, M i)-M g-M ((finRotate 5).symm g) : ℕ) : ℤ) ≤
        ∑ j, (w j*Q j g : ℕ))
    : GridSpan 5 b c r := by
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
    let next := finRotate 5
    let f := cyclicPivotFull97 roster next
    let x := cyclicPivotFirst97 roster
    let s := fun i => M (next i)
    let own := fun i => cyclicPivotLabel97 roster (next i)
    let μ := fun l : Fin r => (l.val : ℂ)
    have hμ : Function.Injective μ := fun _ _ he => Fin.ext (Nat.cast_injective he)
    have hNF (i : Fin 5) : next i ≠ i := by
      intro hh
      apply cyclic_prev_ne98 ha i
      exact next.symm_apply_eq.mpr hh.symm
    have hdisj (i : Fin 5) (k : Fin (s i)) (l : Fin (M i)) : own i k ≠ roster ⟨i,l⟩ := by
      intro he
      change roster ⟨next i,k⟩ = roster ⟨i,l⟩ at he
      exact hNF i (congrArg Sigma.fst (roster.injective he))
    have hrow (i : Fin 5) (l : Fin (M i)) : (roster.symm (roster ⟨i,l⟩)).1 = i :=
      congrArg Sigma.fst (roster.symm_apply_apply ⟨i,l⟩)
    have hFirst (i : Fin 5) (l : Fin (M i)) : x (roster ⟨i,l⟩) = Pi.single i 1 :=
      congrArg (fun j : Fin 5 => Pi.single j (1 : ℂ)) (hrow i l)
    have hFull (i : Fin 5) (l : Fin (M i)) : f (roster ⟨i,l⟩) = Pi.single (next i) 1 :=
      congrArg (fun j : Fin 5 => (Pi.single (next j) 1 : Fin 5 → ℂ)) (hrow i l)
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



end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat BigOperators

theorem a5_grid_ge40_thinB_1015 {b : ℕ} (hb : 40 ≤ b)
    (hf : expected 5 b (5+b+1) = (5*(2*b+3))⌈/⌉4) :
    GridSpan 5 b (5+b+1) (expected 5 b (5+b+1)) := by
  classical
  let c := 5+b+1
  let r := expected 5 b c
  let m := thirdFourM102 b
  let M := thirdFourOwner102 5 b
  let W (g : Fin 5) := c - (M g + M ((finRotate 5).symm g))
  let K (g : Fin 5) := b - M g
  let N (g : Fin 5) := r - M g - M ((finRotate 5).symm g)
  let X (g : Fin 5) : ℤ := ((K g*W g : ℕ) : ℤ) - (N g : ℤ)
  let D (i : Fin 5) := M i + M (finRotate 5 i) - b
  obtain ⟨hT, hM, hW, hD⟩ := third_four_natural_owners102
    (a := 5) (b := b) (by decide) (by omega) hf
  have hm : 20 ≤ m := by dsimp [m, thirdFourM102]; omega
  let ρ := thirdRotate102 5
  let d (i : Fin 5) : Fin 2 :=
    ⟨D i-1, by have h := (hD i).2.1; change D i≤2 at h; omega⟩
  let w (j : Fin 2) := j.val+1
  let Q := thirdShiftQuota102 ρ M d
  have hd (i : Fin 5) : w (d i) = D i := by
    have h := (hD i).1
    change 1≤D i at h
    change D i-1+1=D i
    omega
  have hw (j : Fin 2) : w j ≤ 2 := by
    have h := j.isLt
    change j.val+1≤2
    omega
  let pp (j : Fin 2) := thirdShortShiftPlan103 ρ M d (fun j => w j+1)
    (fun i g => i≠g ∧ finRotate 5 i≠g)
    (third_rotate_legal102 (by decide : 4≤5))
    (fun j => by
      have h := j.isLt
      change j.val+1+1=2 ∨ j.val+1+1=3
      omega)
    (fun i => by have hi : m≤M i := (hM i).1; omega) j
  have hR : (∑ g,M g)=r := hT
  let roster : (Σ g, Fin (M g)) ≃ Fin r :=
    (Fintype.equivFin _).trans (finCongr (by
      simpa only [Fintype.card_sigma,Fintype.card_fin] using hR))
  have hct (g : Fin 5) : M g+M ((finRotate 5).symm g)<c := by
    have hg : 4≤W g := (hW g).1
    dsimp [W] at hg
    omega
  have hClass (i : Fin 5) : b-M (finRotate 5 i)+w (d i)=M i := by
    rw [hd]
    exact (hD i).2.2.1
  have hK (g : Fin 5) : (∑ j, (w j+1)*((Q j g+W g-1)/W g)) ≤ K g := by
    have hwide : 4≤W g := (hW g).1
    change (∑ j, (w j+1)*((thirdShiftQuota102 ρ M d j g+W g-1)/W g)) ≤ K g
    rw [third_shift_weighted_slot102 ρ M d w g (by omega)]
    have hq := directFour_ceil_width102 (by decide : 0<4) hwide (hM (ρ.symm g)).2.1
    change (M (ρ.symm g)+W g-1)/W g≤(m+1+4-1)/4 at hq
    have hp := Nat.mul_le_mul (show w (d (ρ.symm g))+1≤3 by have hh := hw (d (ρ.symm g)); omega) hq
    have hk : m-2≤K g := (hW g).2.1
    exact hp.trans (show 3*((m+1+4-1)/4)≤K g by omega)
  apply a5_width_canonical_origin_1015 (by decide : 3≤5) M roster d Q w
    (fun j => (pp j).val) (fun g => (hM g).2.2) hct (fun g => (hW g).2.2)
    hClass (fun g j p _ => ((pp j).property p).trans (hW g).1) hK
  intro g
  rw [hR]
  change X g ≤ ((∑ j, w j*thirdShiftQuota102 ρ M d j g : ℕ):ℤ)
  rw [third_shift_weighted_delivery102,hd]
  have hx := (hD (ρ.symm g)).2.2.2
  change X (ρ (ρ.symm g)) ≤ ((M (ρ.symm g)*D (ρ.symm g) : ℕ):ℤ) at hx
  rw [ρ.apply_symm_apply,Nat.mul_comm] at hx
  exact hx

#print axioms a5_grid_ge40_thinB_1015
end RectangularH3.Backwards107
