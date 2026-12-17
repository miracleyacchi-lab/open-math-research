import Mathlib.Algebra.Order.BigOperators.Group.Finset
import FortyEightSampling133
import Mathlib.Tactic.Linarith

/-! Conditional sample mean and T* in FORTYEIGHT §3. The actual evaluation
rank estimate and pointwise cut-product estimate have explicit interfaces.
All averages are exact finite sums. -/
namespace RectangularH3.FortyEight
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n b : ℕ}

def sampleRetention133 (n b : ℕ) (B C H : K) : K :=
  1 - ((n : K) / b) * H * C / B

def sampleTstar133 (n b : ℕ) (B C H N : K) : K :=
  sampleRetention133 n b B C H * min B N - ((n : K) / b) * N

/-- The clipped cut-product bound suffices to multiply the smaller
of the original rank and fixed support size. No positive pointwise
retention assumption is needed. -/
theorem evaluation_cut_lower133 {B C H S O Loss R D : K}
    (hB : 0 < B) (hC : 0 ≤ C) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hO : 0 ≤ O) (hL : 0 ≤ Loss) (hD : 0 ≤ D)
    (hBcut : B ≤ R + C*H) (hEval : min R (S-O-Loss) ≤ D) :
    (1-C/B*H)*min B S-O-Loss ≤ D := by
  let a : K := 1-C/B*H
  have hm : 0 ≤ min B S := le_min hB.le hS
  by_cases ha : 0 ≤ a
  · have ha1 : a ≤ 1 :=
      sub_le_self _ (mul_nonneg (div_nonneg hC hB.le) hH)
    have hmul : a*B = B-C*H := by
      dsimp only [a]
      field_simp [hB.ne']
    have hR : a*min B S ≤ R := calc
      _ ≤ a*B := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
      _ = B-C*H := hmul
      _ ≤ R := sub_le_iff_le_add.mpr hBcut
    have hmin : a*min B S ≤ S := calc
      _ ≤ 1*min B S := mul_le_mul_of_nonneg_right ha1 hm
      _ ≤ S := by simpa only [one_mul] using (min_le_right B S)
    have h : a*min B S-O-Loss ≤ min R (S-O-Loss) :=
      le_min (by linarith) (by linarith)
    exact h.trans hEval
  · have hh : a*min B S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hm
    change a*min B S-O-Loss ≤ D
    linarith

private theorem owner_mean_le133 {f g : OrderedOwners133 n b → K} (hfg : ∀ e, f e ≤ g e) :
    ownerSampleMean133 f ≤ ownerSampleMean133 g := by
  unfold ownerSampleMean133
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => hfg e)
    (Nat.cast_nonneg _)

private theorem owner_mean_affine133 (hnb : n ≤ b) (a c d : K)
    (x y : OrderedOwners133 n b → K) :
    ownerSampleMean133 (fun e => a-c*x e-y e-d*x e) =
      a-c*ownerSampleMean133 x-ownerSampleMean133 y-d*ownerSampleMean133 x := by
  have hc : (Fintype.card (OrderedOwners133 n b) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sample_count_pos133 hnb).ne'
  unfold ownerSampleMean133
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp [hc]

/-- Eq. (8) and the ordered low-product estimate yield the exact
conditional bound using the expected omitted support, not the maximum
support loss. Here R is the actual cut product rank and D the actual
evaluation rank, cast to the scalar field when used geometrically. -/
theorem supported_conditional_bound133 {I : Type*} (hb : 0 < b) (hnb : n ≤ b)
    (support : Finset I) (owner : I → Fin b) (h : Fin b → K)
    {B C Q : K} (hB : 0 < B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hh : ∀ j, 0 ≤ h j)
    (R D : OrderedOwners133 n b → K) (hD : ∀ e, 0 ≤ D e)
    (hCut : ∀ e, B ≤ R e + C*cutsAt133 h e)
    (hEval : ∀ e, min (R e) ((support.card : K)-(omittedSupported133 support owner e : K)-
      Q*cutsAt133 h e) ≤ D e) :
    sampleRetention133 n b B C (∑ j, h j) * min B (support.card : K) -
      ((n : K) / b) * (support.card : K) - ((n : K) / b) * Q * (∑ j, h j) ≤
      ownerSampleMean133 D := by
  let m : K := min B (support.card : K)
  have hp (e : OrderedOwners133 n b) :
      m-(C/B*m)*cutsAt133 h e-(omittedSupported133 support owner e : K)-Q*cutsAt133 h e ≤ D e := by
    have h := evaluation_cut_lower133 hB hC (Finset.sum_nonneg (fun i _ => hh (e i)))
      (Nat.cast_nonneg support.card) (Nat.cast_nonneg (omittedSupported133 support owner e))
      (mul_nonneg hQ (Finset.sum_nonneg (fun i _ => hh (e i)))) (hD e) (hCut e) (hEval e)
    convert h using 1
    dsimp only [m,cutsAt133]
    ring
  have hm := owner_mean_le133 hp
  rw [owner_mean_affine133 hnb,cut_mean133 hb hnb,supported_omission_mean133 hb hnb] at hm
  convert hm using 1
  dsimp only [m,sampleRetention133]
  ring

/-- Positivity of T* promotes the fixed supported word to the code
dimension v; the omitted-support cost is also scaled, not charged
again as a fixed na loss. -/
theorem tstar_scale133 {B C H N S v rho : K}
    (hB : 0 < B) (hN : 0 < N) (hS0 : 0 ≤ S) (hSN : S ≤ N)
    (hSupport : N*(v/rho) ≤ S)
    (hT : 0 < sampleTstar133 n b B C H N) :
    sampleTstar133 n b B C H N * (v/rho) ≤
      sampleRetention133 n b B C H * min B S - ((n : K)/b)*S := by
  let a : K := sampleRetention133 n b B C H
  let t : K := sampleTstar133 n b B C H N
  let l : K := (n : K)/b
  have hl : 0 ≤ l := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm : 0 ≤ min B N := le_min hB.le hN.le
  have ha : 0 ≤ a := by
    by_contra! hh
    have hnon := mul_nonpos_of_nonpos_of_nonneg hh.le hm
    have hnon' : 0 ≤ l*N := mul_nonneg hl hN.le
    change 0 < a*min B N-l*N at hT
    linarith
  have hsn0 : 0 ≤ S/N := div_nonneg hS0 hN.le
  have hsn1 : S/N ≤ 1 := (div_le_iff₀ hN).mpr (by simpa only [one_mul] using hSN)
  have hmin : S/N * min B N ≤ min B S := by
    apply le_min
    · calc
        _ ≤ 1 * min B N := mul_le_mul_of_nonneg_right hsn1 hm
        _ ≤ B := by simpa only [one_mul] using min_le_left B N
    · calc
        _ ≤ S/N*N := mul_le_mul_of_nonneg_left (min_le_right B N) hsn0
        _ = S := div_mul_cancel₀ _ hN.ne'
  have hv : v/rho ≤ S/N := (le_div_iff₀ hN).mpr (by simpa only [mul_comm] using hSupport)
  calc
    _ ≤ t*(S/N) := mul_le_mul_of_nonneg_left hv hT.le
    _ = a*(S/N*min B N)-l*S := by
      dsimp only [t,sampleTstar133]
      change (a*min B N-l*N)*(S/N) = _
      field_simp [hN.ne']
    _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left hmin ha) _

theorem supported_tstar_mean133 {I : Type*} (hb : 0 < b) (hnb : n ≤ b)
    (support : Finset I) (owner : I → Fin b) (h : Fin b → K)
    {B C Q N v rho : K} (hB : 0 < B) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hh : ∀ j, 0 ≤ h j)
    (hN : 0 < N) (hSN : (support.card : K) ≤ N) (hSupport : N*(v/rho) ≤ support.card)
    (hT : 0 < sampleTstar133 n b B C (∑ j, h j) N)
    (R D : OrderedOwners133 n b → K) (hD : ∀ e, 0 ≤ D e)
    (hCut : ∀ e, B ≤ R e + C*cutsAt133 h e)
    (hEval : ∀ e, min (R e) ((support.card : K)-(omittedSupported133 support owner e : K)-
      Q*cutsAt133 h e) ≤ D e) :
    sampleTstar133 n b B C (∑ j, h j) N * (v/rho) -
      ((n : K)/b)*Q*(∑ j, h j) ≤ ownerSampleMean133 D := by
  have hs := tstar_scale133 hB hN (Nat.cast_nonneg support.card) hSN hSupport hT
  exact (sub_le_sub_right hs _).trans (supported_conditional_bound133 hb hnb
    support owner h hB hC hQ hh R D hD hCut hEval)

#print axioms supported_conditional_bound133
#print axioms tstar_scale133
#print axioms supported_tstar_mean133
end
end RectangularH3.FortyEight
