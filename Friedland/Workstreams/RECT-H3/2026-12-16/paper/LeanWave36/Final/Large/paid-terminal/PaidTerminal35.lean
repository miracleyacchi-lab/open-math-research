import FlagAssembly34
import FlagCuts34
import SlopeCaps35

/-! The owner-payment gate crosses the canonical negative boundary:
    one pays a genuine positive owner deficiency and does not
    reinterpret an integer budget as a rank assertion. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c H M K B q n g : ℕ}

theorem paid_local35 (hs : Strict a b c) (hv : GenuineMax33 a b c H M)
    (hk : K ≤ a) (hb : K+M ≤ b)
    (he : deficit a b c+B=K*(L a b+1-K)) : K*M ≤ H+B := by
  obtain ⟨u,hu,_,_,hg⟩ := hv
  have hr := (hk.trans hs.ordered₁).trans (hs.ordered₂.trans (strict_labels28 hs)).le
  let t := Fin.castLEEmb hr
  have hx := batch_preimage34 (word_family31 u hu) hs hk hb t
    (hg.mono fun _ hz i => (hz.2.1 i).ge)
  obtain ⟨z,⟨hz,hi⟩,hh⟩ := ((hg.and (lift_open28 (radial_independent28
    (expected_pos_lt_product hs).2.le))).and hx).nonempty
  have h := hh.2 (wordSpanQ31 u z) (fun _ => inf_le_right)
  rw [(pair_ranks34 u z hi hz.1).1,min_eq_left (by omega : deficit a b c ≤ K*(L a b+1-K))] at h
  omega

theorem near_exit35 (hs : Strict a b c) (hb : 32*a ≤ b)
    (hl : 3*L a b ≤ c) (hk : 5 ≤ K) (hK : K ≤ a)
    (ht : L a b ≤ 2*(K*K)) (hB : B ≤ K*K)
    (he : deficit a b c + B = K*(L a b+1-K))
    (hgap : expected a b c+L a b+g ≤ K*(c-L a b)+deficit a b c)
    (hpay : B*(c-L a b) ≤ n*g)
    (hv : GenuineMax33 a b c H M) (h : SharpWindow33 a b c H M) (hn : n ≤ M) : False := by
  have hx := h.2.2.1
  have hlm := h.1.2.2.2.2.1
  have hsaturate : deficit a b c ≤ K*(L a b+1-K) := by omega
  by_cases hsmall : K+M ≤ b
  · have hF := strict_flag34 (d:=M) hs hv h.1 hK hsaturate
      (fun p hp => Or.inl (le_min le_rfl (by omega)))
    have hP := paid_local35 hs hv hK hsmall he
    exact paid_impossible35 (Nat.sub_add_cancel hlm) hx.le (by omega) hF hP hgap hpay hn
  have hcost := h.2.2.2.2.2.1
  have htri := h.2.2.2.2.1
  have hwidth : K ≤ M ∧ 15*(L a b-M) ≤ L a b ∧ 12*K ≤ L a b := by
    unfold L at *
    omega
  have hh : K*L a b ≤ deficit a b c+2*(K*K) := by
    have h' : K*(L a b+1-K)+K*K = K*L a b+K := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : K≤L a b+1),Nat.mul_add,Nat.mul_one]
    omega
  have hF := strict_flag34 (d:=M-K) hs hv h.1 hK hsaturate
    (fun p hp => Or.inr (by omega))
  exact near_impossible35 (by omega : 0 < L a b) hl
    (Nat.add_sub_of_le (show H ≤ deficit a b c by omega))
    (Nat.add_sub_of_le hlm) hwidth.1 hcost (by omega) hwidth.2.1
    hk hwidth.2.2 ht hh (critical34 hs) (slack34 hs) hF htri (actual_clip34 hs hv hK hsaturate)

theorem paid_grid35 (hs : Strict a b c) (hb : 32*a ≤ b)
    (hq : CubicWindow33 a b c q) (hk : 5 ≤ K) (hK : K ≤ a)
    (ht : L a b ≤ 2*(K*K)) (hB : B ≤ K*K)
    (he : deficit a b c + B = K*(L a b+1-K))
    (hgap : expected a b c+L a b+g ≤ K*(c-L a b)+deficit a b c)
    (hpay : B*(c-L a b) ≤ n*g)
    (hn : 512*(n-1) ≤ a ∧ 32*(n-1) ≤ q) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,M,hv,h,hsmall,_⟩ := sharp_mixed33 hs hq hf
  exact near_exit35 hs hb hq.1 hk hK ht hB he hgap hpay hv h (by omega)

#print axioms paid_local35
#print axioms near_exit35
#print axioms paid_grid35
end
end RectangularH3.FortyEight

/-! A checkable gate across the open negative interval below f(K). -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c K Q E r t B g : ℕ}

theorem paid_gap35 (ht : 40 ≤ t) (hq : 8*t ≤ Q) (hc : c=t+Q)
    (hK : 8 ≤ K) (hD : t ≤ 2*(K*K))
    (he : E+B+K*K=K*t+K) (hg : 4*g ≤ Q) (hsl : r*t<E*c+t+c) :
    r+t+g ≤ K*Q+E := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<t)
  have hk := Nat.mul_le_mul_left K hK
  rw [Nat.mul_comm K 8] at hk
  have h₁ := Nat.mul_le_mul_left Q (show 7*t+16*E ≤ 16*(K*t) by omega)
  have h₂ := Nat.mul_le_mul_left t hq
  have h₃ := Nat.mul_le_mul_left Q ht
  have h₄ := Nat.mul_le_mul_left t hg
  rw [hc] at hsl
  linarith only [hsl,h₁,h₂,h₃,h₄,hq,Nat.zero_le Q]

theorem near_clean35 (hs : Strict a b c) (hb : 32*a ≤ b)
    (hc : 9*L a b ≤ c) (hk : 8 ≤ K) (hK : 16*K ≤ a)
    (ha : a*a ≤ K^3) (ht : L a b ≤ 2*(K*K))
    (he : deficit a b c + B = K*(L a b+1-K))
    (hB : 128*B ≤ K) : GridSpan a b c (expected a b c) := by
  let t := L a b
  let Q := c-t
  let g := Q/4
  have ht' : 40 ≤ t ∧ K ≤ t ∧ b+1 ≤ t := by unfold t L;omega
  have hq : 8*t ≤ Q := by unfold Q t;omega
  have hs' : deficit a b c+B+K*K=K*t+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel (by omega : K≤L a b+1),Nat.mul_add,Nat.mul_one]
  have hpay : B*Q ≤ (4*B+1)*g := by
    have h := Nat.mul_le_mul_left B (show Q ≤ 4*g+3 by unfold g;omega)
    have h' : 3*B ≤ g := by unfold g;omega
    linarith only [h,h']
  have hcub : CubicWindow33 a b c K := by
    refine ⟨by omega,by omega,by omega,?_,ha⟩
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
    have h := Nat.mul_le_mul_left K (show b+K+1 ≤ t by unfold t L;omega)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h
    omega
  have hB' : B ≤ K*K := by
    have h := Nat.mul_le_mul_left K (show 1≤K by omega)
    rw [Nat.mul_one] at h
    omega
  exact paid_grid35 hs hb hcub (by omega) (by omega) ht hB' he
    (paid_gap35 ht'.1 hq (by omega) hk ht hs' (by unfold g;omega) (slack34 hs))
    hpay (by omega)

#print axioms paid_gap35
#print axioms near_clean35
end
end RectangularH3.FortyEight

/-! An unbounded negative-budget family certifying that the paid
    criterion genuinely crosses below f(K), not merely the equality
    or nonnegative region. All estimates hold for every K≥16384. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c K : ℕ}

theorem column_shape35 (h : 16384 ≤ K) (ha : a=128*K)
    (hb : b+128*K=2*(K*K)+2)
    (hc : c+16256*K+7999=254*(K*K)) :
    Strict a b c ∧ 32*a≤b ∧ 9*L a b≤c ∧ a*a≤K^3 ∧ L a b=2*(K*K) := by
  have h₁ : 16384*K ≤ K*K := Nat.mul_le_mul_right K h
  have h₂ : K*K ≤ b := by omega
  have h₃ : 1024*(K*K) ≤ a*b := Nat.mul_le_mul (by omega) h₂
  have h₄ : a*b=(a-1)*(b-1)+(a-1)+(b-1)+1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  refine ⟨⟨by omega,by omega,by omega,by unfold Upper;omega⟩,
    by omega,by unfold L;omega,?_,by unfold L;omega⟩
  rw [ha,show 128*K*(128*K)=16384*(K*K) by ring,
    show K^3=K*(K*K) by ring]
  exact Nat.mul_le_mul_right _ h

theorem column_delta35 {F d : ℕ}
    (ha : a=128*K) (hb : b+128*K=2*(K*K)+2)
    (hd : d+16256*K+7999=256*(K*K))
    (hf : F+K*K=K*(2*(K*K))+K) :
    d*F+8257*(K*K)+7999*K = a*b*(2*(K*K))+2*K*(K*K) := by
  subst a
  have h₁ := congrArg (fun v : ℕ => v*F) hd
  have h₂ := congrArg (fun v : ℕ => 256*(K*K)*v) hf
  have h₃ := congrArg (fun v : ℕ => (16256*K+7999)*v) hf
  have h₄ := congrArg (fun v : ℕ => (128*K)*v*(2*(K*K))) hb
  linarith only [h₁,h₂,h₃,h₄]

theorem column_bounds35 {F d E A : ℕ} (h : 16384≤K)
    (hd : d+16256*K+7999=256*(K*K))
    (hδ : d*F+8257*(K*K)+7999*K = A+2*K*(K*K))
    (h₀ : d*E ≤ A) (h₁ : A<d*E+d) :
    E<F ∧ 128*(F-E) ≤ K := by
  have hx := Nat.mul_le_mul_right K h
  have hy := Nat.mul_le_mul_right (K*K) h
  have hz := congrArg (fun v : ℕ => v*K) hd
  have he₀ : d*E<d*F := by linarith only [h₀,hδ,h,hy,hx]
  have he : E<F := Nat.lt_of_mul_lt_mul_left he₀
  have hp : 0<d := by omega
  refine ⟨he,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  have he' : d*(F-E)+d*E=d*F := by rw [← Nat.mul_add,Nat.sub_add_cancel he.le]
  linarith only [hδ,h₁,he',hz,hd,h,hx]

theorem column_negative35 (h : 16384 ≤ K) (ha : a=128*K)
    (hb : b+128*K=2*(K*K)+2)
    (hc : c+16256*K+7999=254*(K*K)) :
    Strict a b c ∧ (K-1)*L a b < deficit a b c ∧
      deficit a b c < K*(L a b+1-K) ∧ GridSpan a b c (expected a b c) := by
  obtain ⟨hs,hw,hl,hsq,hL⟩ := column_shape35 h ha hb hc
  let F := K*(L a b+1-K)
  let E := deficit a b c
  let r := expected a b c
  let d := L a b+c
  have hx := Nat.mul_le_mul_right K h
  have hd : d+16256*K+7999=256*(K*K) := by unfold d;omega
  have hf : F+K*K=K*(2*(K*K))+K := by
    unfold F
    rw [← Nat.mul_add,Nat.sub_add_cancel (show K≤L a b+1 by omega),hL,Nat.mul_add,Nat.mul_one]
  have hδ := column_delta35 ha hb hd hf
  have hA : a*b*(2*(K*K)) = d*E+r*L a b-E*c := by
    have he : a*b=E+r := (Nat.sub_add_cancel (expected_pos_lt_product hs).2.le).symm
    rw [← hL,he,Nat.add_mul]
    unfold d
    have hx' : (L a b+c)*E=E*L a b+E*c := by ring
    omega
  have h₀ : d*E ≤ a*b*(2*(K*K)) := by
    have hh : E*c≤r*L a b := critical34 hs
    omega
  have h₁ : a*b*(2*(K*K)) < d*E+d := by
    have hh : r*L a b<E*c+L a b+c := slack34 hs
    unfold d at *
    omega
  obtain ⟨hlt,hpay⟩ := column_bounds35 h hd hδ h₀ h₁
  have he : E+(F-E)=F := Nat.add_sub_of_le hlt.le
  refine ⟨hs,?_,hlt,near_clean35 hs hw hl (by omega : 8≤K) (by omega) hsq hL.le he hpay⟩
  have hpred : (K-1)*L a b+L a b = K*(2*(K*K)) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ K),hL]
  change (K-1)*L a b < E
  omega

theorem negative_family35 (K : ℕ) (h : 16384 ≤ K) :
    let a := 128*K
    let b := 2*(K*K)+2-128*K
    let c := 254*(K*K)-(16256*K+7999)
    Strict a b c ∧ (K-1)*L a b < deficit a b c ∧
      deficit a b c < K*(L a b+1-K) ∧ GridSpan a b c (expected a b c) := by
  have hx := Nat.mul_le_mul_right K h
  exact column_negative35 h rfl (by omega) (by omega)

#print axioms column_shape35
#print axioms column_delta35
#print axioms column_bounds35
#print axioms column_negative35
#print axioms negative_family35
end
end RectangularH3.FortyEight
