import Mathlib.Algebra.Ring.Parity
import Lean.Elab.Tactic.Omega

namespace RectangularH3.ThirdG9
/-- Original G9 slack specialized to c=L+3. No direct-Four or wide proof
is re-entered. -/
theorem shortfall_bounds {t L n σ : ℕ} (ht : 6 ≤ t) (hL : 4*t ≤ L)
    (hσ : σ < 2*L+3) (heq : n*L+σ = (L+3)*(t*(t-1))) :
    t*(t-1)-1 ≤ n ∧ n < t*(t-1)+(t-1) := by
  let T := t*(t-1)
  change n*L+σ = (L+3)*T at heq
  change T-1 ≤ n ∧ n < T+(t-1)
  rw [Nat.add_mul, Nat.mul_comm L T] at heq
  have hT : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  constructor
  · by_contra hh
    have h := Nat.mul_le_mul_right L (show n+2 ≤ T by omega)
    rw [Nat.add_mul] at h
    omega
  · by_contra hh
    have h := Nat.mul_le_mul_right L (show T+(t-1) ≤ n by omega)
    rw [Nat.add_mul] at h
    have hv := Nat.mul_le_mul_left (t-1) hL
    have hprod : (t-1)*(4*t) = 4*T := by dsimp [T]; ac_rfl
    rw [hprod] at hv
    omega

/-- Third-gap parity excludes the odd singleton count in the odd-demand
branch of original G9. -/
theorem odd_demand_even_shortfall {a b t L R n : ℕ} (ht : 1 ≤ t)
    (hL : L+2=a+b) (hL' : t ≤ L)
    (he : R+t*(L-t+1)=a*b) (hn : n+R=(L+3)*t)
    (hD : Odd ((t-1)*(L-t))) : Even n ∧ Even t := by
  have hD₁ := Nat.odd_iff.mp (Nat.odd_mul.mp hD).1
  have hD₂ := Nat.odd_iff.mp (Nat.odd_mul.mp hD).2
  have ht₀ : t % 2 = 0 := by omega
  have hL₁ : L % 2 = 1 := by omega
  have hsum : (a+b)%2=1 := by omega
  have hsum' := Nat.add_mod a b 2
  have hprod : (a*b)%2=0 := by
    rw [Nat.mul_mod]
    have hh : a%2=0 ∨ b%2=0 := by omega
    rcases hh with h | h <;> simp [h]
  have hE : (t*(L-t+1))%2=0 := by rw [Nat.mul_mod,ht₀]; simp
  have hc : ((L+3)*t)%2=0 := by rw [Nat.mul_mod,ht₀]; simp
  have hR : R%2=0 := by omega
  exact ⟨Nat.even_iff.mpr (by omega), Nat.even_iff.mpr ht₀⟩

/-- For q in the nondivisible range, the special source can take stars of
exactly two consecutive weights from distinct ordinary donor groups. The
numbers of those two star weights are m−r and r, and at least one original
group remains untouched. -/
theorem special_source_star_budget {t L q v : ℕ} (ht : 6 ≤ t)
    (hL : 4*t ≤ L) (hq : 1 ≤ q) (hqt : q ≤ t-2)
    (hv : (L-t+1)/2 ≤ v) :
    let w := max 3 q
    let H := L-2*t+q+1
    let h := (q*H+1)/2
    let m := h/w
    let r := h%w
    3≤w ∧ w+1≤t-1 ∧ r≤m ∧ m<v ∧
      (m-r)*w+r*(w+1)=h := by
  dsimp only
  let w := max 3 q
  let H := L-2*t+q+1
  let h := (q*H+1)/2
  let m := h/w
  let r := h%w
  change 3≤w ∧ w+1≤t-1 ∧ r≤m ∧ m<v ∧ (m-r)*w+r*(w+1)=h
  have hw : 3≤w := le_max_left _ _
  have hw' : w+1≤t-1 := by dsimp [w]; omega
  have hwpos : 0<w := by omega
  have hr : r<w := Nat.mod_lt _ hwpos
  have hdiv : h = r+w*m := (Nat.mod_add_div h w).symm
  have hm : r≤m ∧ m<v := by
    by_cases hq3 : 3≤q
    · have hwe : w=q := max_eq_right hq3
      have hHlow : 2*(q-1)≤H := by dsimp [H]; omega
      have hlo := Nat.mul_le_mul_left q hHlow
      have hlo' : q*(2*(q-1)) = (q-1)*q*2 := by ac_rfl
      rw [hlo'] at hlo
      have hlm : q-1 ≤ m := by
        dsimp [m]
        rw [hwe]
        apply (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr
        dsimp [h]
        omega
      have hHup : H ≤ 2*(H/2)+1 := by omega
      have hup := Nat.mul_le_mul_left q hHup
      have hh : h < (H/2+1)*q := by
        dsimp [h]
        rw [Nat.add_mul, Nat.one_mul]
        have haux : q*(2*(H/2)+1) = (H/2)*q*2+q := by
          rw [Nat.mul_add, Nat.mul_one]
          congr 1
          ac_rfl
        rw [haux] at hup
        omega
      have hmH : m < H/2+1 := by
        dsimp [m]
        rw [hwe]
        exact (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr hh
      have hgap : H+2 ≤ L-t+1 := by dsimp [H]; omega
      constructor
      · omega
      · omega
    · have hwe : w=3 := max_eq_left (by omega)
      have hH : 12≤H := by dsimp [H]; omega
      have hh₁ := Nat.le_mul_of_pos_left H (by omega : 0<q)
      have hh₂ := Nat.mul_le_mul_right H (by omega : q≤2)
      have hm₀ : m=h/3 := by dsimp [m]; rw [hwe]
      have hHdef : H = L-2*t+q+1 := rfl
      have hmH : m≤H/3 := by dsimp [h] at hm₀; omega
      constructor
      · dsimp [h] at hm₀
        omega
      · omega
  refine ⟨hw,hw',hm.1,hm.2,?_⟩
  rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm m w] 
  have hle : r*w≤w*m := by rw [Nat.mul_comm r w]; exact Nat.mul_le_mul_left w hm.1
  omega

#print axioms shortfall_bounds
#print axioms odd_demand_even_shortfall
#print axioms special_source_star_budget
end RectangularH3.ThirdG9
