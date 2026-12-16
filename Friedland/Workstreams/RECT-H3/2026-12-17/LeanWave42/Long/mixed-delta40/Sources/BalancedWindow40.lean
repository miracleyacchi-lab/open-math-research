import LongSigns40
import PolarHessian38
import PencilExit39

/-! Numerical specialization for the unbounded balanced band.
The two required geometric bounds here are obtained from the
true polar and the simultaneous auxiliary pencil. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c H M q p v e K g : ℕ}

structure MixedWindow40 (a b c H M p v e K g : ℕ) : Prop where
  owners : p ≤ a
  horizontal : expected a b c-p ≤ (a-p)*b
  vertical : expected a b c-p ≤ (b-p)*a
  seats : H+p*v < p*(M+1)
  outside : 8*p ≤ expected a b c-H
  thickness : 8*v ≤ M
  height : g+(expected a b c+H+(L a b-M)) = a*b
  gate : PencilGate39 a b c (expected a b c-1) e K
  records : e+(a*b-g) ≤ expected a b c-1+v*v
  cost : (a+b+(a+b))*(a+b) < e*g

theorem window_width40 (hs : Strict a b c) (hf : ¬SpanAt a b c)
    (hq : 800≤q) (ha : 1000*q≤a)
    (hc : 20*L a b≤c) (hlo : q*L a b≤deficit a b c)
    (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1)))
    (hj : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M) :
    a<3*(L a b-M) ∧ q*(L a b-M)≤2*(deficit a b c-H-(L a b-M)) := by
  let t := L a b
  let r := expected a b c
  let E := deficit a b c
  let w := t-M
  have hb := hs.ordered₁
  have ht : 0<t := by unfold t L;omega
  have hr : r+E=a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hE : 4*E≤a*b := deficit_scale32 hs (by omega)
  have hr₀ : 3*E≤r := by omega
  have hc₀ : q*c≤r := by
    apply Nat.le_of_mul_le_mul_right _ ht
    have h₀ := Nat.mul_le_mul_right c hlo
    have h₁ := critical34 hs
    unfold r t
    linarith only [h₀,h₁]
  have hroom : 2*(a+b)<r := by
    apply lt_trans _ (strict_labels28 hs)
    unfold L at hc
    omega
  obtain ⟨s,hsk,_,hD⟩ := actual_double35 hs hj.basic (show q+1≤a by omega) hneg hroom
  have hH := h.1.2.1
  have h₃ : E-H≤(q+1)*w := by
    have hs₀ : 0<s := by
      by_contra! hh
      rw [show s=0 by omega,Nat.zero_mul] at hD
      omega
    exact hD.trans (Nat.mul_le_mul hsk (by unfold w t;omega))
  obtain ⟨k,_,hk,hp,_⟩ := polar_charge38 hs hf hj h
  have h₄ := width_sign40 hq hb hE hr₀ hc₀ hH hk hp h₃
  have hM := h.1.2.2.2.2.1
  have h₅ := h.2.2.1
  have h₆ := h.1.2.2.2.2.2
  refine ⟨h₄,?_⟩
  apply gap_sign40 (show 0<c by unfold t at ht;omega) (show L a b≤c by omega) hq
    (show 0<L a b-M by omega) (Nat.add_sub_of_le hM) _ _ hc₀ (slack34 hs) h₆
  · omega
  · change H<E at hH
    omega

theorem balanced_window40 (hs : Strict a b c) (hf : ¬SpanAt a b c)
    (hq : 800≤q) (ha : 1000*q≤a) (hb : b≤2*a)
    (hc : 20*L a b≤c) (hlo : q*L a b≤deficit a b c)
    (he : deficit a b c < (q+1)*L a b)
    (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1)))
    (hj : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M) :
    MixedWindow40 a b c H M (4*q/3) (M/8) (a/6) (3*(a/6))
      (deficit a b c-H-(L a b-M)) := by
  let p := 4*q/3
  let e := a/6
  let v := M/8
  let w := L a b - M
  let r := expected a b c
  let E := deficit a b c
  let g := E-H-w
  have hab := hs.ordered₁
  have h₀ : 0<p ∧ p≤a ∧ 13*q≤10*p ∧ 3*p≤4*q := by unfold p;omega
  have h₁ : 0<e ∧ 6*e≤a ∧ a≤7*e ∧ e≤a := by unfold e;omega
  have h₂ : 4*b≤3*L a b ∧ L a b≤3*a ∧ b≤L a b := by unfold L;omega
  have h₃ : p*b ≤ E := by
    change p*b ≤ deficit a b c
    linarith only [Nat.mul_le_mul_right b h₀.2.2.2,Nat.mul_le_mul_left q h₂.1,hlo]
  have h₄ := (Nat.mul_le_mul_left p hab).trans h₃
  have hr : r+E=a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hr₀ : 3*(a*b)≤4*r := pencil_scale39 hs (by omega)
  have he₀ : H+c≤r := h.2.1
  have hM : a<10*M := by
    apply pencil_ten39 hs (by omega) hf hj h
    have hh := Nat.mul_le_mul_right (L a b) hq
    omega
  have hv : 8*v≤M ∧ M≤9*v := by unfold v;omega
  have hw : w≤L a b := Nat.sub_le _ _
  have hH : 10*H≤11*q*M := height_sign40 hq hc (ceil_scale38 hs he) hw h.1.2.2.2.2.2
  have hD : H+w<E := h.2.2.1
  have hg : g+(r+H+w)=a*b := by unfold g;omega
  obtain ⟨hw₀,hg₀⟩ := window_width40 hs hf hq ha hc hlo hneg hj h
  refine ⟨h₀.2.1,?_,?_,slots_sign40 h₀.1 h₀.2.2.1 hv.1 hH,?_,hv.1,hg,?_,?_,?_⟩
  · change r-p ≤ (a-p)*b
    rw [Nat.sub_mul]
    omega
  · change r-p ≤ (b-p)*a
    rw [Nat.sub_mul,Nat.mul_comm b a]
    omega
  · change 8*p ≤ r-H
    omega
  · refine ⟨h₁.1,fun k hk hl => ?_,pencil_sign40 h₁.1 h₁.2.1 (by omega) hr₀⟩
    have hh := gate_min39 hab hr₀ hl hk
    change 3*e≤k
    omega
  · have hh := record_sign40 hq ha hM hv.2 (hw.trans h₂.2.1) h₁.2.2.2 hH
    change e+(a*b-g) ≤ r-1+v*v
    omega
  · exact product_sign40 (by omega) hb hq hw₀ h₁.2.2.1 hg₀

#print axioms window_width40
#print axioms balanced_window40
end
end RectangularH3.FortyEight
