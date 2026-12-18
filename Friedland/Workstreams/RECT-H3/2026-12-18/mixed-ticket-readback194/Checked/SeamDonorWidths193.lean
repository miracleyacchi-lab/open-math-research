import SeamCyclicIdentity193

/-! Consecutive-bit estimates for the actual SEVEN owner allocation.
They are proved by telescoping the modular increments, without a search
over any dimension. -/
namespace RectangularH3.SmallWide

private theorem seam_residue_step193 {a : ℕ} [NeZero a] (h i : ZMod a) :
    (h*(i+1)).val+a*seamMechanical193 h i=(h*i).val+h.val := by
  have hval : (h*(i+1)).val=((h*i).val+h.val)%a := by
    rw [mul_add,mul_one,ZMod.val_add]
  rw [hval,seamMechanical193]
  exact Nat.mod_add_div _ _

theorem seam_two_bits193 {a : ℕ} [NeZero a] (h i : ZMod a)
    (hl : 2*h.val<a) : seamMechanical193 h i+seamMechanical193 h (i+1)≤1 := by
  have s0 := seam_residue_step193 h i
  have s1 := seam_residue_step193 h (i+1)
  have hj : (h*i).val<a := ZMod.val_lt _
  by_contra! hb
  have h2 : 2≤seamMechanical193 h i+seamMechanical193 h (i+1) := by omega
  have H := Nat.mul_le_mul_left a h2
  rw [Nat.mul_add] at H
  omega

theorem seam_four_bits193 {a : ℕ} [NeZero a] (h i : ZMod a)
    (hl : 4*h.val<a) :
    seamMechanical193 h i+seamMechanical193 h (i+1)+
      seamMechanical193 h (i+2)+seamMechanical193 h (i+3)≤1 := by
  have s0 := seam_residue_step193 h i
  have s1 := seam_residue_step193 h (i+1)
  have s2 := seam_residue_step193 h (i+2)
  have s3 := seam_residue_step193 h (i+3)
  have q2 : i+1+1=i+2 := by ring
  have q3 : i+2+1=i+3 := by ring
  rw [q2] at s1
  rw [q3] at s2
  have hj : (h*i).val<a := ZMod.val_lt _
  by_contra! hb
  have h2 : 2≤seamMechanical193 h i+seamMechanical193 h (i+1)+
      seamMechanical193 h (i+2)+seamMechanical193 h (i+3) := by omega
  have H := Nat.mul_le_mul_left a h2
  simp only [Nat.mul_add] at H
  omega

/-- The upper-seam third-next width exceeds the actual donor divisor.
The integer K formula is b-m-u_i; h.val/a is the owner-remainder
density. The hypothesis on the deficit is exactly Δ>3/2. -/
theorem seam_third_next_width193 {a : ℕ} [NeZero a] (h i : ZMod a)
    (b m : ℕ)
    (hΔ : (3:ℝ)/2 < 3*((b:ℝ)-m-(h.val:ℝ)/(a:ℝ))-b) :
    let u := seamMechanical193 h
    let K (j : ZMod a) : ℤ := (b:ℤ)-m-u j
    K (i+3) > (b:ℤ)-K i-K (i+1) := by
  let u := seamMechanical193 h
  let k : ℤ := (b:ℤ)-m-1
  let s : ℤ := (b:ℤ)-3*k
  let H := (h.val:ℝ)/(a:ℝ)
  have hr : (3:ℝ)/2 < 3*(1-H)-(s:ℝ) := by
    dsimp [s,k,H]
    push_cast
    linarith only [hΔ]
  have ha : (0:ℝ)<a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have Hr0 : 0≤H := div_nonneg (Nat.cast_nonneg _) ha.le
  have hs : s≤1 := by
    by_contra! hno
    have hi : (2:ℤ)≤s := by omega
    have hR : (2:ℝ)≤s := by exact_mod_cast hi
    linarith only [hr,Hr0,hR]
  have z0 := seamMechanical_bit193 h i
  have z1 := seamMechanical_bit193 h (i+1)
  have z3 := seamMechanical_bit193 h (i+3)
  have h0 : 0≤(u i:ℤ) := Int.natCast_nonneg _
  have h1 : 0≤(u (i+1):ℤ) := Int.natCast_nonneg _
  have h3 : 0≤(u (i+3):ℤ) := Int.natCast_nonneg _
  have z0' : (u i:ℤ)≤1 := by exact_mod_cast z0
  have z1' : (u (i+1):ℤ)≤1 := by exact_mod_cast z1
  have z3' : (u (i+3):ℤ)≤1 := by exact_mod_cast z3
  have bound : s+(u i:ℤ)+(u (i+1):ℤ)+(u (i+3):ℤ)≤2 := by
    by_cases hneg : s≤ -1
    · omega
    by_cases hzero : s=0
    · have hsz : (s:ℝ)=0 := by exact_mod_cast hzero
      have hn : 2*h.val<a := by
        have hh : H< (1:ℝ)/2 := by linarith only [hr,hsz]
        have hm : (h.val:ℝ)<(1:ℝ)/2*a := (div_lt_iff₀ ha).mp hh
        have hm' : (2:ℝ)*h.val<a := by linarith only [hm]
        exact_mod_cast hm'
      have slab := seam_two_bits193 h i hn
      have slab' : (u i:ℤ)+(u (i+1):ℤ)≤1 := by exact_mod_cast slab
      omega
    · have hone : s=1 := by omega
      have hs1 : (s:ℝ)=1 := by exact_mod_cast hone
      have hn : 4*h.val<a := by
        have hh : H<(1:ℝ)/4 := by linarith only [hr,hs1]
        have hm : (h.val:ℝ)<(1:ℝ)/4*a := (div_lt_iff₀ ha).mp hh
        have hm' : (4:ℝ)*h.val<a := by linarith only [hm]
        exact_mod_cast hm'
      have slab := seam_four_bits193 h i hn
      have slab' : (u i:ℤ)+(u (i+1):ℤ)+(u (i+2):ℤ)+(u (i+3):ℤ)≤1 := by exact_mod_cast slab
      have h2 : 0≤(u (i+2):ℤ) := Int.natCast_nonneg _
      omega
  change (b:ℤ)-m-u (i+3) > (b:ℤ)-((b:ℤ)-m-u i)-((b:ℤ)-m-u (i+1))
  dsimp only [s,k] at bound
  omega

#print axioms seam_two_bits193
#print axioms seam_four_bits193
#print axioms seam_third_next_width193
end RectangularH3.SmallWide
