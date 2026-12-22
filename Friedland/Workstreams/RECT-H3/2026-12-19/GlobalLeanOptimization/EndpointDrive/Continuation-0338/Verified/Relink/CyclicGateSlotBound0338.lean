import CyclicShiftNativeGate0338

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- The uniform slot field, summed over the actual permutations, imposes
a global budget independent of the particular cyclic owner word. -/
theorem permutation_native_slot_budget0338 {a b c r : ℕ} {M : Fin a → ℕ}
    (ρ : Fin a ≃ Fin a) (hR : (∑ i,M i)=r)
    (hroom : ∀ g,M g≤b) (hpos : ∀ i,0<M i)
    (hct : ∀ g,M g+M ((finRotate a).symm g)<c)
    (hfullPrev : ∀ g,b≤M g+M ((finRotate a).symm g))
    (hslot : ∀ g,
      let i:=ρ.symm g
      let t:=c-(M g+M ((finRotate a).symm g))
      (cyclicWidth0338 b M i+1)*((M i+t-1)/t)≤b-M g) :
    3*r+a ≤ 2*(a*b) := by
  have hfull (i : Fin a) : b ≤ M i + M (finRotate a i) := by
    have hf := hfullPrev (finRotate a i)
    rw [Equiv.symm_apply_apply] at hf
    omega
  have hrow (g : Fin a) :
      M (ρ.symm g) +
        M (finRotate a (ρ.symm g)) + M g + 1 ≤ 2*b := by
    let i := ρ.symm g
    let t := c-(M g+M ((finRotate a).symm g))
    have ht : 0<t := Nat.sub_pos_of_lt (hct g)
    have hm : 0<M i := hpos i
    have hq : 1 ≤ (M i+t-1)/t := by
      apply (Nat.le_div_iff_mul_le ht).mpr
      omega
    have hs := hslot g
    change (cyclicWidth0338 b M i+1)*((M i+t-1)/t)≤b-M g at hs
    have hw : cyclicWidth0338 b M i+1≤b-M g := by
      calc
        _ = (cyclicWidth0338 b M i+1)*1 := by simp
        _ ≤ (cyclicWidth0338 b M i+1)*((M i+t-1)/t) := Nat.mul_le_mul_left _ hq
        _ ≤ _ := hs
    change M i+M (finRotate a i)+M g+1≤2*b
    have hf := hfull i
    have hg := hroom g
    unfold cyclicWidth0338 at hw
    omega
  have hsum1 : (∑ g : Fin a, M (ρ.symm g))=r :=
    (Equiv.sum_comp ρ.symm M).trans hR
  have hsum2 : (∑ g : Fin a, M (finRotate a (ρ.symm g)))=r := by
    calc
      _ = ∑ i : Fin a, M (finRotate a i) :=
        Equiv.sum_comp ρ.symm (fun i=>M (finRotate a i))
      _ = ∑ i : Fin a, M i := Equiv.sum_comp (finRotate a) M
      _ = r := hR
  have hs : (∑ g : Fin a, (M (ρ.symm g)+
      M (finRotate a (ρ.symm g))+M g+1)) ≤
        (∑ g : Fin a, 2*b) := Finset.sum_le_sum (fun g _=> hrow g)
  have hh : r+r+r+a ≤ a*(2*b) := by
    simpa only [Finset.sum_add_distrib, hsum1, hsum2, hR, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one] using hs
  have he : a*(2*b)=2*(a*b) := by ac_rfl
  rw [he] at hh
  omega

theorem cyclic_native_slot_budget0338 {a b c r : ℕ} {M : Fin a → ℕ}
    (h : CyclicShiftNativeGate0338 a b c r M) :
    3*r+a ≤ 2*(a*b) := by
  apply permutation_native_slot_budget0338 (thirdRotate102 a) h.total
    (fun g=>(h.room g).le) ?_ h.ct h.full h.slot
  intro i
  have hf:=h.full (finRotate a i)
  rw [Equiv.symm_apply_apply] at hf
  have hm:=h.room (finRotate a i)
  omega

#print axioms permutation_native_slot_budget0338
#print axioms cyclic_native_slot_budget0338
end RectangularH3.EarlyTransport46
