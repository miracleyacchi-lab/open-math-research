import PaidTerminal35
import AspectExit36
import StarDouble35

/-! Exact broad-contact payment and full-contact squeeze, with no aspect cut. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c K B H M r E Q t g : ℕ}

theorem horizon36 (hs : Strict a b c) (hk : 16 ≤ K)
    (hK : 16*K ≤ a) (he : deficit a b c ≤ K*L a b) :
    7*L a b ≤ c := by
  let t := L a b
  let r := expected a b c
  let E := deficit a b c
  have hb := hs.ordered₁
  have ht : 8*t+16 ≤ 16*b ∧ 1 ≤ t := by unfold t L;omega
  have hab : r+E = a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have h₁ := Nat.mul_le_mul_left K ht.1
  have h₂ := Nat.mul_le_mul_right b hK
  change E ≤ K*t at he
  have hr : 7*(K*t)+16*K ≤ r := by linarith only [h₁,h₂,hab,he]
  by_contra! hc
  change c < 7*t at hc
  have h₃ := Nat.mul_le_mul_right t hr
  have h₄ := Nat.mul_le_mul_right c he
  have h₅ := Nat.mul_le_mul_left (K*t) hc.le
  have h₆ := Nat.mul_le_mul_right t hk
  have hsl : r*t < E*c+t+c := slack34 hs
  linarith only [hsl,h₃,h₄,h₅,h₆,hc,ht.2]

theorem horizon_area36 (ht : L a b ≤ 2*(K*K)) (hk : 16 ≤ K)
    (hb : a ≤ b) : 3*(a*b) ≤ 4*K^4 := by
  have hk' := Nat.mul_le_mul hk hk
  have h : 4*(a+b) ≤ 9*(K*K) := by unfold L at ht;omega
  have hh := Nat.mul_le_mul h h
  have hs : 4*(a*b) ≤ (a+b)*(a+b) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hb
    rw [hu]
    linarith only [Nat.zero_le (u*u)]
  linarith only [hh,hs,Nat.zero_le (K^4)]

theorem horizon_gap36 (ht : 40 ≤ t) (hq : 6*t ≤ Q) (hc : c=t+Q)
    (hK : 16 ≤ K) (hD : t ≤ 2*(K*K))
    (he : E+B+K*K=K*t+K) (hg : 4*g ≤ Q) (hsl : r*t<E*c+t+c) :
    r+t+g ≤ K*Q+E := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<t)
  have hk := Nat.mul_le_mul_left K hK
  rw [Nat.mul_comm K 16] at hk
  have h₁ := Nat.mul_le_mul_left Q (show 15*t+32*E ≤ 32*(K*t) by omega)
  have h₂ := Nat.mul_le_mul_left t hq
  have h₃ := Nat.mul_le_mul_left Q ht
  have h₄ := Nat.mul_le_mul_left t hg
  rw [hc] at hsl
  linarith only [hsl,h₁,h₂,h₃,h₄,hq,Nat.zero_le Q]

theorem horizon_exit36 (hs : Strict a b c) (hc : 7*L a b ≤ c) (hk : 16 ≤ K)
    (hK : 16*K ≤ a) (ht : L a b ≤ 2*(K*K))
    (he : deficit a b c + B = K*(L a b+1-K)) (hB : 192*B ≤ b)
    (hgap : expected a b c+L a b+g ≤ K*(c-L a b)+deficit a b c)
    (hpay : B*(c-L a b) ≤ M*g)
    (hv : GenuineMax33 a b c H M) (h : SharpWindow33 a b c H M) : False := by
  have hb := hs.ordered₁
  have hx := h.2.2.1
  have hlm := h.1.2.2.2.2.1
  have hsaturate : deficit a b c ≤ K*(L a b+1-K) := by omega
  have hka : K ≤ a := by omega
  by_cases hsmall : K+M ≤ b
  · have hF := strict_flag34 (d:=M) hs hv h.1 hka hsaturate
      (fun p hp => Or.inl (le_min le_rfl (by omega)))
    have hP := paid_local35 hs hv hka hsmall he
    exact paid_impossible35 (Nat.sub_add_cancel hlm) hx.le (by omega) hF hP hgap hpay le_rfl
  have hcost := h.2.2.2.2.2.1
  have hwidth : K ≤ M ∧ 32*(L a b-M) ≤ 17*L a b ∧ 24*K ≤ L a b ∧ b ≤ L a b := by
    unfold L at *
    omega
  have hh : 96*(K*L a b) ≤ 96*deficit a b c+97*(K*K) := by
    have h' : K*(L a b+1-K)+K*K = K*L a b+K := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : K≤L a b+1),Nat.mul_add,Nat.mul_one]
    omega
  have hroom : 2*(a+b) < expected a b c := by
    apply lt_trans _ (strict_labels28 hs)
    unfold L at hc
    omega
  have hF := strict_flag34 (d:=M-K) hs hv h.1 hka hsaturate
    (fun p hp => Or.inr (by omega))
  exact aspect_exit35 (by omega : 0 < L a b) hc
    (Nat.add_sub_of_le (show H ≤ deficit a b c by omega))
    (Nat.add_sub_of_le hlm) hwidth.1 hcost (by omega) hwidth.2.1
    hk hwidth.2.2.1 ht hh (critical34 hs) (slack34 hs) hF (actual_double35 hs hv hka hsaturate hroom)

theorem horizon_grid36 (hs : Strict a b c) (hk : 16 ≤ K) (hK : 16*K ≤ a)
    (ht : L a b ≤ 2*(K*K))
    (he : deficit a b c + B = K*(L a b+1-K))
    (hB : 192*B ≤ b) : GridSpan a b c (expected a b c) := by
  let t := L a b
  let Q := c-t
  let g := Q/4
  have hb := hs.ordered₁
  have ht' : 40 ≤ t ∧ K ≤ t ∧ b+1 ≤ t := by unfold t L;omega
  have hElo : K ≤ deficit a b c / b := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
    have h' := Nat.mul_le_mul_left K (show b+K ≤ L a b+1-K by unfold L;omega)
    rw [Nat.mul_add] at h'
    omega
  have hEhi : deficit a b c ≤ K*L a b := by
    have h' := Nat.mul_le_mul_left K (show L a b+1-K ≤ L a b by omega)
    omega
  have hc := horizon36 hs hk hK hEhi
  have hq : 6*t ≤ Q := by unfold Q t;omega
  have hs' : deficit a b c+B+K*K=K*t+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel (by omega : K≤L a b+1),Nat.mul_add,Nat.mul_one]
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,M,hv,h,_⟩ := all_depths33 hs (by omega) hf
  have hfloor := aspect_mixed_floor35 hs hc hk hK (horizon_area36 ht hk hb) hElo hEhi hv h.1
  have hpay : B*Q ≤ M*g := by
    have hx := Nat.mul_le_mul_left B (show Q ≤ 4*g+3 by unfold g;omega)
    have hy : 3*B ≤ g := by unfold g;omega
    have hz := Nat.mul_le_mul_right g (show 4*B+1 ≤ M by omega)
    linarith only [hx,hy,hz]
  have hgap := horizon_gap36 (g:=g) (c:=c) ht'.1 hq (by omega) hk ht hs'
    (by unfold g;omega) (slack34 hs)
  exact horizon_exit36 hs hc hk hK ht he hB hgap hpay hv h

theorem whole_layer36 (hs : Strict a b c)
    (hk : 16 ≤ K) (hK : 16*K ≤ a)
    (hw : 192*(L a b-K*(K-1)) ≤ b)
    (hl : (K-1)*L a b < deficit a b c)
    (hu : deficit a b c < K*(L a b+1-K)) :
    GridSpan a b c (expected a b c) := by
  let B := K*(L a b+1-K)-deficit a b c
  have he : deficit a b c + B = K*(L a b+1-K) := Nat.add_sub_of_le hu.le
  have ht : b ≤ L a b ∧ K ≤ L a b := by unfold L;omega
  have h₀ : (K-1)*L a b+L a b = K*L a b := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (show L a b ≤ K*L a b from Nat.le_mul_of_pos_left _ (by omega))]
  have h₁ : K*(K-1)+K=K*K := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (show K ≤ K*K from Nat.le_mul_of_pos_left _ (by omega))]
  have h₂ : deficit a b c+B+K*K=K*L a b+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel (by omega : K≤L a b+1),Nat.mul_add,Nat.mul_one]
  exact horizon_grid36 hs hk hK (by omega) he (by omega)

#print axioms horizon36
#print axioms horizon_area36
#print axioms horizon_gap36
#print axioms horizon_exit36
#print axioms horizon_grid36
#print axioms whole_layer36
end
end RectangularH3.FortyEight
