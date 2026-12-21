import A5ActualWidthThinB1015

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat BigOperators

private theorem a5_odd_rank_min1104 {b : ℕ}
    (hf : expected 5 b (5+b+1)=(5*(2*b+3))⌈/⌉4) (ho : b%2≠0) : 65≤b := by
  have ht := (third_four_trigger_iff102 (a := 5) (b := b) (by decide)).mp
    (show thirdLiteralExpected101 5 b (5+b+1) = (5*(2*b+3))⌈/⌉4 from hf)
  change 5*(6*5-3)<(5*(2*b+3)+4-4*((5*(2*b+3))⌈/⌉4))*(2*5+2*b-1) at ht
  have he : (5*(2*b+3))⌈/⌉4 = (5*(2*b+3)+4-1)/4 := rfl
  rw [he] at ht
  have hr : 5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4)=1 := by omega
  rw [hr] at ht
  omega

theorem a5_four_rank_ge20_1104 {b : ℕ}
    (hf : expected 5 b (5+b+1)=(5*(2*b+3))⌈/⌉4) : 20≤b := by
  by_cases heven : b%2=0
  · have ht := (third_four_trigger_iff102 (a := 5) (b := b) (by decide)).mp
      (show thirdLiteralExpected101 5 b (5+b+1) = (5*(2*b+3))⌈/⌉4 from hf)
    change 5*(6*5-3)<(5*(2*b+3)+4-4*((5*(2*b+3))⌈/⌉4))*(2*5+2*b-1) at ht
    have he : (5*(2*b+3))⌈/⌉4 = (5*(2*b+3)+4-1)/4 := rfl
    rw [he] at ht
    have hr : 5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4)=3 := by omega
    rw [hr] at ht
    omega
  · exact (by decide : 20≤65).trans (a5_odd_rank_min1104 hf heven)

private theorem a5_short_packet_budget1104 {b : ℕ}
    (hf : expected 5 b (5+b+1)=(5*(2*b+3))⌈/⌉4)
    (hshort : b≤28) (hne : b≠24) :
    let m := thirdFourM102 b
    b=2*m ∧ 3*((m+1+4-1)/4)≤m-1 := by
  have hb := a5_four_rank_ge20_1104 hf
  have heven : b%2=0 := by
    by_contra hodd
    have hi := a5_odd_rank_min1104 hf hodd
    omega
  dsimp [thirdFourM102]
  omega

private theorem a5_even_target_capacity1104 {b m M : ℕ}
    (he : b=2*m) (hM : M≤m+1) : m-1≤b-M := by omega

theorem a5_grid_short_ne24_1104 {b : ℕ} (hshort : b ≤ 28) (hne : b ≠ 24)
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
  have hb : 20≤b := a5_four_rank_ge20_1104 hf
  obtain ⟨hT, hM, hW, hD⟩ := third_four_natural_owners102
    (a := 5) (b := b) (by decide) (by omega) hf
  have hm : 6≤m := by dsimp [m,thirdFourM102]; omega
  have hbgt : b=2*m ∧ 3*((m+1+4-1)/4)≤m-1 :=
    a5_short_packet_budget1104 hf hshort hne
  obtain ⟨hb_eq,hslot⟩ := hbgt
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
    have hk : m-1≤K g := a5_even_target_capacity1104 hb_eq (hM g).2.1
    exact hp.trans (hslot.trans hk)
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

#print axioms a5_four_rank_ge20_1104
#print axioms a5_grid_short_ne24_1104
end RectangularH3.Backwards107
