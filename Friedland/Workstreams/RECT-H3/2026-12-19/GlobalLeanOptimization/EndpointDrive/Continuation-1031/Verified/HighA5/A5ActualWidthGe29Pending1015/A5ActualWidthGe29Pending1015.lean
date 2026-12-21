import A5ActualWidthThinB1015

/- Pending; not run.
   New work is the a=5 rank-Four band 29≤b<40. The fixed width origin
   and b≥40 endpoint are imported as checked declarations. -/

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat BigOperators

theorem a5_grid_ge29_lt40_thinB_pending1015 {b : ℕ} (hb : 29 ≤ b) (hshort : b < 40)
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
  have hEven : b % 2 = 0 := by
    by_contra hOdd
    have ht := (third_four_trigger_iff102 (a := 5) (b := b) (by decide)).mp
      (show thirdLiteralExpected101 5 b (5+b+1) = (5*(2*b+3))⌈/⌉4 from hf)
    change 5*(6*5-3)<(5*(2*b+3)+4-4*((5*(2*b+3))⌈/⌉4))*(2*5+2*b-1) at ht
    have hceil : (5*(2*b+3))⌈/⌉4 = (5*(2*b+3)+4-1)/4 := rfl
    rw [hceil] at ht
    have hτ : 5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4)=1 := by omega
    rw [hτ] at ht
    omega
  have hm : 15 ≤ m := by dsimp [m, thirdFourM102]; omega
  have hb_eq : b = 2*m := by dsimp [m,thirdFourM102]; omega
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
    have hk : m-1≤K g := by
      have hMg : M g≤m+1 := (hM g).2.1
      change m-1≤b-M g
      omega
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

theorem a5_grid_ge29_thinB_pending1015 {b : ℕ} (hb : 29 ≤ b)
    (hf : expected 5 b (5+b+1)=(5*(2*b+3))⌈/⌉4) :
    GridSpan 5 b (5+b+1) (expected 5 b (5+b+1)) := by
  by_cases h : 40≤b
  · exact a5_grid_ge40_thinB_1015 h hf
  · exact a5_grid_ge29_lt40_thinB_pending1015 hb (Nat.lt_of_not_ge h) hf

#print axioms a5_grid_ge29_lt40_thinB_pending1015
#print axioms a5_grid_ge29_thinB_pending1015
end RectangularH3.Backwards107
