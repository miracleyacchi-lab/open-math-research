import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The exact cyclic sawtooth mean used at the lower seam.
Reflection about a maximum residue proves the half-range bound without
a coprimality assumption, a gcd formula, or a table of widths. -/
open scoped BigOperators
namespace RectangularH3.SmallWide

private theorem residue_reflection193 {n : ℕ} [NeZero n] (h p : ZMod n)
    (hp : ∀ i : ZMod n, (h*i).val ≤ (h*p).val) :
    2 * (∑ i : ZMod n, ((h*i).val : ℝ)) = (n : ℝ) * ((h*p).val : ℝ) := by
  classical
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun i => p-i
      invFun := fun i => p-i
      left_inv := fun i => by ring
      right_inv := fun i => by ring }
  have hr (i : ZMod n) :
      ((h*(e i)).val : ℝ) + ((h*i).val : ℝ) = ((h*p).val : ℝ) := by
    change ((h*(p-i)).val : ℝ) + ((h*i).val : ℝ) = _
    rw [mul_sub, ZMod.val_sub (hp i), Nat.cast_sub (hp i)]
    ring
  have hsum := congrArg (fun z : ZMod n → ℝ => ∑ i : ZMod n, z i) (funext hr)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hsum
  have hperm : (∑ i : ZMod n, ((h*(e i)).val : ℝ)) =
      ∑ i : ZMod n, ((h*i).val : ℝ) :=
    e.sum_comp (fun i : ZMod n => ((h*i).val : ℝ))
  rw [hperm] at hsum
  linarith only [hsum]

private theorem seam_sawtooth_sum193 {n : ℕ} [NeZero n] (h d j : ZMod n) :
    (∑ i : ZMod n, (((h*(j+d)).val : ℝ) - ((h*(i+d)).val : ℝ))) ≤
        (n:ℝ)*((n:ℝ)-1)/2 := by
  classical
  obtain ⟨p,_,hp0⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n))
    (fun i => (h*i).val) ⟨0,Finset.mem_univ _⟩
  have hp (i : ZMod n) := hp0 i (Finset.mem_univ _)
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun i => i+d
      invFun := fun i => i-d
      left_inv := fun i => by ring
      right_inv := fun i => by ring }
  have hperm : (∑ i : ZMod n, ((h*(i+d)).val : ℝ)) =
      ∑ i : ZMod n, ((h*i).val : ℝ) :=
    e.sum_comp (fun i : ZMod n => ((h*i).val : ℝ))
  have hp' : ((h*(j+d)).val : ℝ) ≤ ((h*p).val : ℝ) := by exact_mod_cast hp (j+d)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hpN : (h*p).val+1 ≤ n := Nat.succ_le_of_lt (ZMod.val_lt _)
  have hpR : ((h*p).val : ℝ)+1 ≤ n := by exact_mod_cast hpN
  have hm1 := mul_le_mul_of_nonneg_left hp' hn
  have hm2 := mul_le_mul_of_nonneg_left (show ((h*p).val : ℝ) ≤ (n:ℝ)-1 by linarith) hn
  rw [Finset.sum_sub_distrib,hperm]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  linarith only [residue_reflection193 h p hp,hm1,hm2]

/-- Normalized discrepancy after reading off the three sawtooth coefficients
and a term of range at most four. The q hypotheses express equation (1)
of SEVEN as differences, so no choice of additive constant is needed. -/
theorem seam_discrepancy_mean193 {n : ℕ} [NeZero n]
    (h : ZMod n) (C : ZMod n → ℕ) (j : ZMod n)
    (A B D : ℝ) (hA : 0≤A) (hB : 0≤B) (hD : 0≤D)
    (err : ZMod n → ℝ) (hzero : C j=0)
    (herr : ∀ i,err i-err j≤4)
    (hq : ∀ i, (C i : ℝ)-(C j : ℝ) =
      A*(((h*(j+1)).val:ℝ)-((h*(i+1)).val:ℝ)) +
      B*(((h*(j+2)).val:ℝ)-((h*(i+2)).val:ℝ)) +
      D*(((h*(j+3)).val:ℝ)-((h*(i+3)).val:ℝ)) + (err i-err j)) :
    (∑ i, (C i:ℝ))/(n:ℝ) ≤ ((n:ℝ)-1)*(A+B+D)/2+4 := by
  classical
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let S (k : ZMod n) (i : ZMod n) :=
    (((h*(j+k)).val:ℝ)-((h*(i+k)).val:ℝ))
  have hs (k) : (∑ i, S k i) ≤ (n:ℝ)*((n:ℝ)-1)/2 :=
    seam_sawtooth_sum193 h k j
  have he : (∑ i : ZMod n, (err i-err j)) ≤ (n:ℝ)*4 := calc
    _ ≤ ∑ _i : ZMod n, (4:ℝ) := Finset.sum_le_sum (fun i _ => herr i)
    _ = _ := by simp [ZMod.card,nsmul_eq_mul]
  have hsum : (∑ i, (C i:ℝ)) =
        A*(∑ i, S 1 i)+B*(∑ i, S 2 i)+D*(∑ i, S 3 i)
        +∑ i, (err i-err j) := by
    calc
      _ = ∑ i, (A*S 1 i+B*S 2 i+D*S 3 i+(err i-err j)) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa [S,hzero] using hq i
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  apply (div_le_iff₀ hn).mpr
  rw [hsum]
  calc
    _ ≤ A*((n:ℝ)*((n:ℝ)-1)/2)+B*((n:ℝ)*((n:ℝ)-1)/2)+
        D*((n:ℝ)*((n:ℝ)-1)/2)+(n:ℝ)*4 := by
      linarith only [mul_le_mul_of_nonneg_left (hs 1) hA,
        mul_le_mul_of_nonneg_left (hs 2) hB,
        mul_le_mul_of_nonneg_left (hs 3) hD,he]
    _ = _ := by field_simp; ring

/-- The exact remainder term of SEVEN (1). Mechanical bits and
the fractional slack are bounded separately, so their combined span
is at most four. -/
noncomputable def seamBinarySlack193 {n : ℕ} [NeZero n]
    (u : ZMod n → ℕ) (σ i : ZMod n) : ℝ :=
  -(u (i+1):ℝ)-(u (i+2):ℝ)-(u (i+1):ℝ)*(u (i+2):ℝ)
    + ((σ*(i+3)).val:ℝ)/(n:ℝ)

theorem seamBinarySlack_range193 {n : ℕ} [NeZero n]
    (u : ZMod n → ℕ) (σ : ZMod n) (hu : ∀ i, u i≤1) (i : ZMod n) :
    -3 ≤ seamBinarySlack193 u σ i ∧ seamBinarySlack193 u σ i ≤ 1 := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : (u (i+1):ℝ)≤1 := by exact_mod_cast hu (i+1)
  have h2 : (u (i+2):ℝ)≤1 := by exact_mod_cast hu (i+2)
  have h10 : (0:ℝ)≤u (i+1) := Nat.cast_nonneg _
  have h20 : (0:ℝ)≤u (i+2) := Nat.cast_nonneg _
  have hmul0 := mul_nonneg h10 h20
  have hmul1 : (u (i+1):ℝ)*(u (i+2):ℝ) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right h1 h20
    linarith only [hm,h2]
  have hr0 : (0:ℝ)≤((σ*(i+3)).val:ℝ)/(n:ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hn.le
  have hr : ((σ*(i+3)).val:ℝ)/(n:ℝ)≤1 := by
    apply (div_le_iff₀ hn).mpr
    rw [one_mul]
    exact_mod_cast (ZMod.val_lt (σ*(i+3))).le
  dsimp [seamBinarySlack193]
  constructor <;> linarith only [h1,h2,h10,h20,hmul0,hmul1,hr0,hr]

/-- The arithmetic mean bound (1), reduced to the actual cyclic difference
identity, not to a finite cover or a geometric assumption. The hypotheses
on coefficients permit precisely the positive-coefficient lower seam. -/
theorem seam_discrepancy_of_seven193 {n : ℕ} [NeZero n]
    (h σ : ZMod n) (C u : ZMod n → ℕ) (j : ZMod n)
    (m D y b t : ℝ) (hD : D=2*m-b) (hy : y=t-2*D)
    (hA : 0≤m+D) (hB : 0≤2*m-D-1) (hC : 0≤m+y+(n:ℝ)-3)
    (hzero : C j=0) (hu : ∀ i, u i≤1)
    (hq : ∀ i, (C i:ℝ)-(C j:ℝ) =
      (m+D)*((((h*(j+1)).val:ℝ)-((h*(i+1)).val:ℝ))/(n:ℝ))+
      (2*m-D-1)*((((h*(j+2)).val:ℝ)-((h*(i+2)).val:ℝ))/(n:ℝ))+
      (m+y+(n:ℝ)-3)*((((h*(j+3)).val:ℝ)-((h*(i+3)).val:ℝ))/(n:ℝ))+
      (seamBinarySlack193 u σ i-seamBinarySlack193 u σ j)) :
    (∑ i,(C i:ℝ))/(n:ℝ) ≤
      (1-1/(n:ℝ))*(2*b+t+n-4)/2+4 := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have herr (i) : seamBinarySlack193 u σ i-seamBinarySlack193 u σ j≤4 := by
    linarith only [(seamBinarySlack_range193 u σ hu i).2,
      (seamBinarySlack_range193 u σ hu j).1]
  have chk := seam_discrepancy_mean193 h C j
    ((m+D)/(n:ℝ)) ((2*m-D-1)/(n:ℝ)) ((m+y+(n:ℝ)-3)/(n:ℝ))
    (div_nonneg hA hn.le) (div_nonneg hB hn.le) (div_nonneg hC hn.le)
    (seamBinarySlack193 u σ) hzero herr (fun i => by rw [hq i]; ring)
  -- Here the mean theorem is applied to the unscaled residues. Its
  -- coefficients sum to the actual B divided by the axis length.
  have hsum : (m+D)/(n:ℝ)+(2*m-D-1)/(n:ℝ)+(m+y+n-3)/(n:ℝ) =
      (2*b+t+n-4)/(n:ℝ) := by
    rw [← add_div,← add_div]
    congr 1
    linarith only [hD,hy]
  rw [hsum] at chk
  convert chk using 1 <;> field_simp <;> ring

#print axioms seam_discrepancy_mean193
#print axioms seam_discrepancy_of_seven193
end RectangularH3.SmallWide
