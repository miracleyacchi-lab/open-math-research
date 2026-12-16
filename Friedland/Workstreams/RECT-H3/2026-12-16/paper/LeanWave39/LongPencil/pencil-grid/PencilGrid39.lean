import PencilExit39
import ChargedStars39

/-! Low-contact elimination via auxiliary pencils together with the
exact charged-star bound gives a true integral-grid spanning result. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c K B : ℕ}

theorem pencil_grid39 (hs : Strict a b c) (hk : 17≤K)
    (hlo : (K-1)*L a b < deficit a b c)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hQ : 3*L a b*L a b ≤ (c-L a b)*(K*K))
    (hB : 20*B*L a b ≤ a*(K*K)) :
    GridSpan a b c (expected a b c) := by
  let t := L a b
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 0<t ∧ a≤t := by unfold t L;omega
  have h₁ : (K-1)*t+t=K*t := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega : 0<K))]
  have hK₀ : K≤t+1 := by
    by_contra! hn
    change deficit a b c+B=K*(t+1-K) at he
    rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at he
    omega
  have he' : deficit a b c+B+K*K=K*t+K := by
    change deficit a b c+B=K*(t+1-K) at he
    rw [he,← Nat.mul_add,Nat.sub_add_cancel hK₀,Nat.mul_add,Nat.mul_one]
  have h₀ := Nat.mul_le_mul_left K hk
  rw [Nat.mul_comm K 17] at h₀
  change (K-1)*t<deficit a b c at hlo
  have ht' : 16*(K*K)≤17*t := by omega
  have hQ' : 3*t*t ≤ (c-t)*(K*K) := hQ
  have hc : 3*L a b ≤ c := by
    have hc' : 5*t≤2*(c-t) := by
      apply Nat.le_of_mul_le_mul_right _ ht.1
      linarith only [hQ',Nat.mul_le_mul_left (c-t) ht',Nat.zero_le (t*t)]
    change 3*t≤c
    omega
  have hB' : 20*B≤K*K := by
    apply Nat.le_of_mul_le_mul_right _ ht.1
    rw [Nat.mul_comm (K*K) t]
    exact hB.trans (Nat.mul_le_mul_right _ ht.2)
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,M,hj,h,_,hbad,_⟩ := charged_survivor39 hs hk hlo he hQ hB' hf
  have hE : 19*L a b≤7*deficit a b c := by
    change 19*t≤7*deficit a b c
    have := Nat.mul_le_mul_right t (show 16≤K-1 by omega)
    omega
  have hM := pencil_ten39 hs hc hf hj h hE
  linarith only [hbad,hB,Nat.mul_le_mul_right (K*K) hM.le]

theorem pencil_slope39 (hs : Strict a b c) (hk : 17≤K)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hwide : 3*L a b*L a b + 2*L a b*(K*K) ≤ a*b*K) :
    3*L a b*L a b ≤ (c-L a b)*(K*K) := by
  let t := L a b
  let r := expected a b c
  let E := deficit a b c
  have ha := hs.first
  have hb := hs.ordered₁
  have hE : E+1 ≤ K*t := by
    have hE₀ : 0<E := Nat.sub_pos_of_lt (expected_pos_lt_product hs).2
    change E+B=K*(t+1-K) at he
    have hK₀ : K≤t+1 := by
      by_contra! hn
      rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at he
      omega
    have he' : E+B+K*K=K*t+K := by
      rw [he,← Nat.mul_add,Nat.sub_add_cancel hK₀,Nat.mul_add,Nat.mul_one]
    have h₀ := Nat.mul_le_mul_left K hk
    rw [Nat.mul_comm K 17] at h₀
    omega
  have hr : r+E=a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have h₁ : a*b < K*(t+c) := by
    suffices hh : a*b*t < K*(t+c)*t from Nat.lt_of_mul_lt_mul_right hh
    have hsl : r*t < E*c+t+c := slack34 hs
    rw [← hr]
    linarith only [hsl,Nat.mul_le_mul_right (t+c) hE]
  change 3*t*t + 2*t*(K*K) ≤ a*b*K at hwide
  change 3*t*t ≤ (c-t)*(K*K)
  linarith only [hwide,Nat.mul_le_mul_right K h₁.le,
    Nat.mul_le_mul_right (K*K) (show c≤c-t+t by omega)]

theorem balanced_pencil39 (hs : Strict a b c) (hk : 24≤K) (hb : b≤2*a)
    (hlo : (K-1)*L a b < deficit a b c)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hB : 60*B ≤ K*K) :
    GridSpan a b c (expected a b c) := by
  let t := L a b
  have ha := hs.first
  have hb' := hs.ordered₁
  have ht : t ≤ a+b ∧ t≤3*a := by unfold t L;omega
  have hm : 2*t*t ≤ 9*(a*b) := by
    have h₀ := Nat.mul_le_mul ht.1 ht.1
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hb'
    have h₁ := Nat.mul_le_mul_left x (show x≤a by omega)
    have h₂ := Nat.mul_le_mul_left a (show x≤a by omega)
    rw [hx] at h₀ ⊢
    linarith only [h₀,h₁,h₂]
  have h₁ : (K-1)*t+t=K*t := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega : 0<K))]
  change (K-1)*t<deficit a b c at hlo
  change deficit a b c+B=K*(t+1-K) at he
  have hK₀ : K≤t+1 := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at he
    omega
  have he' : deficit a b c+B+K*K=K*t+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel hK₀,Nat.mul_add,Nat.mul_one]
  have h₀ := Nat.mul_le_mul_left K hk
  rw [Nat.mul_comm K 24] at h₀
  have ht' : 23*(K*K)≤24*t := by omega
  have hwide : 3*t*t+2*t*(K*K) ≤ a*b*K := by
    linarith only [Nat.mul_le_mul_left t ht', Nat.mul_le_mul_left (a*b) hk,hm,
      Nat.zero_le (t*t)]
  apply pencil_grid39 hs (by omega) hlo he (pencil_slope39 hs (by omega) he hwide)
  change 20*B*t≤a*(K*K)
  linarith only [Nat.mul_le_mul_left a hB,Nat.mul_le_mul_left B ht.2]

#print axioms pencil_grid39
#print axioms pencil_slope39
#print axioms balanced_pencil39
end
end RectangularH3.FortyEight

/-! A uniform floor for every first-excess scale. Here E−L is
untruncated when E≥L. The cutoff in the earlier fixed multiples
of L is not used. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c H M : ℕ}

theorem pencil_all39 (hs : Strict a b c) (hc : 3*L a b ≤ c) (hf : ¬SpanAt a b c)
    (hv : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M)
    (hE : L a b ≤ deficit a b c) : a*(deficit a b c-L a b) < 12*deficit a b c*M := by
  let t := L a b
  let E := deficit a b c
  have hM := h.1.2.2.1
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 0<t := by unfold t L;omega
  change t≤E at hE
  change a*(E-t)<12*E*M
  by_cases hn : a≤12*M
  · have h₁ := Nat.mul_lt_mul_of_pos_left (show E-t<E by omega) (show 0<a by omega)
    linarith only [h₁,Nat.mul_le_mul_right E hn]
  let K := (a+1)/2
  let ρ := 2*K/5
  let p := a-ρ
  have hr := pencil_scale39 hs hc
  have h₀ : 0<ρ ∧ 5*ρ≤2*K ∧ a≤7*ρ ∧ 9*ρ≤t ∧ M≤ρ := by
    unfold ρ K t L
    omega
  have hp : p≤a ∧ p+M≤b := by unfold p;omega
  obtain ⟨hh,hsize⟩ := charged_slope39 hs hc hf hv h (by omega)
  have hslot : H+ρ≤p*M := by
    have h₁ := Nat.mul_le_mul_right M (show a+2+4*ρ≤4*p by unfold p ρ K;omega)
    linarith only [hsize,h₁,Nat.le_mul_of_pos_right ρ hM]
  have hg : PencilGate39 a b c (expected a b c-p) ρ K := by
    refine ⟨h₀.1,fun j hj he => ?_,?_⟩
    · have := gate_min39 hb hr he hj
      unfold K
      omega
    · have h₁ := Nat.mul_lt_mul_of_pos_right (gate_count39 (by omega : 12≤b) hr) h₀.1
      rw [show expected a b c-p-ρ+1=expected a b c-a+1 by unfold p;omega]
      have h₂ := Nat.mul_le_mul_left (expected a b c-a+1) (show 3*ρ≤2*(K-ρ) by omega)
      linarith only [h₁,h₂]
  have hpencil := pencil_genuine39 hs hv.basic hp.1 hp.2 le_rfl hslot hg
  change ρ*(E-H)≤(H+ρ)*(t-M) at hpencil
  change 2*H*t<(2*E+t)*M at hh
  have hx : 9*(ρ*(E-t))≤10*H*t := by
    have h₁ := Nat.mul_le_mul_left ρ (show E≤E-H+H by omega)
    have h₂ := Nat.mul_le_mul_left (H+ρ) (Nat.sub_le t M)
    have h₃ := Nat.mul_le_mul_left H h₀.2.2.2.1
    have h₄ := congrArg (fun x : ℕ => ρ*x) (Nat.sub_add_cancel hE)
    linarith only [hpencil,h₁,h₂,h₃,h₄]
  linarith only [hx,hh,Nat.mul_le_mul_right (E-t) h₀.2.2.1,
    Nat.mul_le_mul_right M hE,Nat.zero_le (E*M)]

#print axioms pencil_all39
end
end RectangularH3.FortyEight
