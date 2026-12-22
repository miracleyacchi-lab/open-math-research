import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace RectangularH3.X2

/-- §8.38: min(Kℓ,Pn) positive cells have q complete difference intervals
and one nonempty last ordinary interval (even when it has length P).
The q value here is an interval count, not the degree floor P/ℓ. -/
theorem long_actual_interval_budget1237 (K l P n : ℕ) (hP : 0<P)
    (hN : 0<min (K*l) (P*n)) :
    let N := min (K*l) (P*n)
    let q := (N-1)/P
    q<n ∧
    let z := N-q*P
    0<z ∧ z≤P ∧ q*P+z=N ∧
    ∀ s<N, s/P<q+1 ∧
      (s/P<q → s%P<P) ∧ (s/P=q → s%P<z) := by
  dsimp
  let N := min (K*l) (P*n)
  let q := (N-1)/P
  change q<n ∧ (0<N-q*P ∧ N-q*P≤P ∧ q*P+(N-q*P)=N ∧
    ∀ s<N, s/P<q+1 ∧ (s/P<q → s%P<P) ∧ (s/P=q → s%P<N-q*P))
  have hq : q<n := (Nat.div_lt_iff_lt_mul hP).mpr
    (by have hNn : N ≤ n*P := by dsimp [N]; rw [Nat.mul_comm n P]; exact min_le_right _ _
        change 0<N at hN
        omega)
  have h0 : q*P≤N-1 := by
    have := Nat.div_add_mod (N-1) P
    rw [Nat.mul_comm P] at this
    change q*P+(N-1)%P=N-1 at this
    omega
  have h1 : N≤(q+1)*P := by
    have h : N-1 < (q+1)*P := (Nat.div_lt_iff_lt_mul hP).mp
      (Nat.lt_succ_self q : (N-1)/P<q+1)
    change 0<N at hN
    omega
  refine ⟨hq,by change 0<N at hN; omega,by rw [Nat.add_mul,Nat.one_mul] at h1; omega,by omega,?_⟩
  intro s hs
  have hs1 : s/P < q+1 := (Nat.div_lt_iff_lt_mul hP).mpr (Nat.lt_of_lt_of_le hs h1)
  refine ⟨hs1,fun _ => Nat.mod_lt _ hP,?_⟩
  intro hsq
  have he := Nat.div_add_mod s P
  rw [hsq,Nat.mul_comm P] at he
  omega

/-- §8.27 full interval widths, with the same flattened column index and
residue; when v>0 the transition to q+2 occurs exactly at a positive
continued tail of size less than v. -/
theorem long_complete_width1237 (l q v a : ℕ) (hl : 0<l)
    (hv : 0<v) (hvl : v<l) :
    let P := l*q+v
    let width := (a+P-1)/l-a/l+1
    width = if a%l+v≤l then q+1 else q+2 := by
  dsimp
  have ha := Nat.div_add_mod a l
  have ham : a%l<l := Nat.mod_lt a hl
  have he : a + (l*q+v)-1 = l*(a/l+q)+(a%l+v-1) := by
    rw [Nat.mul_add]
    omega
  rw [he,Nat.mul_add_div hl]
  by_cases h : a%l+v≤l
  · rw [if_pos h, Nat.div_eq_of_lt (by omega : a%l+v-1<l)]
    omega
  · rw [if_neg h, Nat.div_eq_of_lt_le
      (by omega : 1*l≤a%l+v-1) (by rw [Nat.add_mul,Nat.one_mul]; omega :
        a%l+v-1<(1+1)*l)]
    omega

#print axioms long_actual_interval_budget1237
#print axioms long_complete_width1237
end RectangularH3.X2
