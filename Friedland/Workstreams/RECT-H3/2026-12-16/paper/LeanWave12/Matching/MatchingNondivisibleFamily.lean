import MatchingSliceBudget

namespace RectangularH3.Boundary.Matching
open scoped Nat

/-- An unbounded perfect family where the first two ranks are nondivisible.
The proof uses the third-axis matching, not an extrapolated certificate. -/
theorem nondivisible_family {t : ℕ} (ht : 2≤t) (k : ℕ) :
    let a := 2*t+1
    let n := 4*t-1+a*k
    let b := t*n
    let c := (t+1)*n-(2*t-1)
    Strict a b c ∧ L a b<c ∧
      expected a b c=t*c ∧ (¬a∣expected a b c) ∧ (¬b∣expected a b c) ∧
      GridSpan a b c (expected a b c) := by
  intro a n b c
  let d := 2*t-1
  have ha : a=2*t+1 := rfl
  have hn : n+1=4*t+a*k := by dsimp [n]; omega
  have hb : b=t*n := rfl
  have hp : 0<t := by omega
  have hd : d+1=2*t := by dsimp [d]; omega
  have hn4 : 4*t-1≤n := by dsimp [n]; omega
  have hc₀ : (t+1)*n=b+n := by rw [hb,Nat.add_mul,Nat.one_mul]
  have hcd : c+d=(t+1)*n := Nat.sub_add_cancel (by omega)
  have hab : a≤b := by
    have H := Nat.mul_le_mul_left t (show 3≤n by omega)
    omega
  have hbc : b<c := by omega
  have hL : L a b=b+d := by unfold L; omega
  have hlc : L a b<c := by omega
  have hbig : t+1+2*t≤2*t*t := by
    have H := Nat.mul_le_mul_left (2*t) ht
    omega
  have hupper : c<(a-1)*(b-1) := by
    have H := Nat.mul_le_mul_right n hbig
    rw [Nat.add_mul] at H
    have H' := Nat.mul_lt_mul_of_pos_left (show 1<n by omega) (show 0<2*t by omega)
    have hU : (a-1)*(b-1)+2*t=(2*t*t)*n := by
      calc
        _ = (2*t)*(b-1)+(2*t)*1 := by rw [show a-1=2*t by omega,Nat.mul_one]
        _ = (2*t)*(b-1+1) := by rw [Nat.mul_add]
        _ = (2*t*t)*n := by rw [show b-1+1=b by omega,hb]; ring
    omega
  have hs : Strict a b c := ⟨by omega,hab,hbc,hupper⟩
  have hden : a+b+c-2=a*n := by
    have H : a*n=b+(t+1)*n := by rw [ha,hb,show 2*t+1=t+(t+1) by omega,Nat.add_mul]
    omega
  have hR : expected a b c=t*c := by
    have hP : (a*n)*(t*c)=a*b*c := by rw [hb]; ring
    unfold expected
    rw [hden]
    have hD : 0<a*n := Nat.mul_pos (by omega) (by omega)
    have hTC : 0<t*c := Nat.mul_pos hp (by omega)
    refine (ceil_eq_iff hD hTC).2 ⟨?_,hP.ge⟩
    rw [← hP]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hD
  have hNb : ¬ b∣expected a b c := by
    rw [hR]
    intro H
    obtain ⟨u,hu⟩ := H
    rw [hb,Nat.mul_assoc] at hu
    have hcN : n∣c := ⟨u,Nat.eq_of_mul_eq_mul_left hp hu⟩
    have he : n∣c+d := by rw [hcd]; exact dvd_mul_left n (t+1)
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0<d) (by omega : d<n)
      ((Nat.dvd_add_iff_right hcN).2 he)
  let Q := d+(t+1)*k
  have hCq : c=a*Q+(t+1) := by
    have H := congrArg (fun u : ℕ => (t+1)*u) hn
    rw [Nat.mul_add,Nat.mul_one] at H
    have hS : (t+1)*(4*t+a*k)=a*Q+(t+1)+d+(t+1) := by
      have hdc : (d:ℤ)=2*(t:ℤ)-1 := by omega
      have hac : (a:ℤ)=2*(t:ℤ)+1 := by omega
      have Z : ((t:ℤ)+1)*(4*(t:ℤ)+(a:ℤ)*k) =
          (a:ℤ)*((d:ℤ)+((t:ℤ)+1)*k)+((t:ℤ)+1)+(d:ℤ)+((t:ℤ)+1) := by
        rw [hac,hdc]
        ring
      exact_mod_cast Z
    omega
  have hNa : ¬ a∣expected a b c := by
    rw [hR]
    intro H
    have H' : a∣2*(t*c) := dvd_mul_of_dvd_right H 2
    have H₂ : 2*(t*c)=a*(2*t*Q+t)+t := by rw [hCq,ha]; ring
    rw [H₂] at H'
    exact Nat.not_dvd_of_pos_of_lt hp (by omega : t<a)
      ((Nat.dvd_add_iff_right (dvd_mul_right a (2*t*Q+t))).2 H')
  refine ⟨hs,hlc,hR,hNa,hNb,?_⟩
  rw [hR]
  apply grid_of_matching_budget (t:=t) (by omega) (by omega) (by omega) (by omega) (Nat.le_of_eq (Nat.mul_comm c t))
  have hD : t*(a*n)=a*b := by rw [hb]; ring
  rw [← hden,show a+b+c-2=L a b+c by unfold L; omega,Nat.mul_add] at hD
  rw [Nat.add_comm] at hD
  exact hD.ge

#print axioms nondivisible_family
end RectangularH3.Boundary.Matching
