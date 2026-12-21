import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RectangularH3.V21Windows
open scoped BigOperators

/-- The actual modular orbit, shifted by any number of label positions,
visits the gcd-spaced residues equally often. In particular its mean is
not the mean of all a possible remainders. -/
theorem actual_orbit_sum_twice_0027 (a h j : ℕ) (ha : 0<a) :
    2*(∑ i : Fin a, ((i.val+j)*h)%a) = a*(a-Nat.gcd a h) := by
  let g := Nat.gcd a h
  let q := a/g
  let k := h/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left h ha
  have hgA : g ∣ a := Nat.gcd_dvd_left a h
  have hgH : g ∣ h := Nat.gcd_dvd_right a h
  have hA : g*q=a := Nat.mul_div_cancel' hgA
  have hH : g*k=h := Nat.mul_div_cancel' hgH
  have hq : 0<q := Nat.div_pos_iff.mpr ⟨hg,Nat.le_of_dvd ha hgA⟩
  have hcop : Nat.gcd q k=1 := (Nat.coprime_div_gcd_div_gcd hg).gcd_eq_one
  let em : Fin g × Fin q ≃ Fin a := finProdFinEquiv.trans (finCongr hA)
  let p (i : Fin q) : Fin q := ⟨((i.val+j)*k)%q,Nat.mod_lt _ hq⟩
  have hinj : Function.Injective p := by
    intro x y hh
    have hm : ((x.val+j)*k) ≡ ((y.val+j)*k) [MOD q] := congrArg Fin.val hh
    have he : x.val+j ≡ y.val+j [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop hm
    have hyd : x.val ≡ y.val [MOD q] := by
      exact Nat.ModEq.add_right_cancel' j he
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using hyd)
  let ep : Fin q ≃ Fin q := Equiv.ofBijective p ⟨hinj,Finite.surjective_of_injective hinj⟩
  have hcell (x : Fin g × Fin q) : (((em x).val+j)*h)%a = g*(ep x.2).val := by
    have he : (em x).val = x.2.val+q*x.1.val := rfl
    rw [he]
    calc
      ((x.2.val+q*x.1.val+j)*h)%a = (g*((x.2.val+q*x.1.val+j)*k))%(g*q) := by
        rw [hA,← hH]
        congr 1
        ring
      _ = g*(((x.2.val+q*x.1.val+j)*k)%q) := Nat.mul_mod_mul_left _ _ _
      _ = g*(ep x.2).val := by
        change g*(((x.2.val+q*x.1.val+j)*k)%q)=g*(((x.2.val+j)*k)%q)
        rw [show (x.2.val+q*x.1.val+j)*k=(x.2.val+j)*k+q*(x.1.val*k) by ring]
        rw [Nat.add_mul_mod_self_left]
  have hsum :
      (∑ i : Fin a, ((i.val+j)*h)%a) = g*(g*(∑ i : Fin q, i.val)) := by
    calc
      (∑ i : Fin a, ((i.val+j)*h)%a) =
          ∑ x : Fin g × Fin q, (((em x).val+j)*h)%a := (em.sum_comp _).symm
      _ = ∑ x : Fin g × Fin q, g*(ep x.2).val :=
        Finset.sum_congr rfl fun x _ => hcell x
      _ = g*(g*(∑ i : Fin q, i.val)) := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum,ep.sum_comp,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        rfl
  have ht : 2*(∑ i : Fin q, i.val) = q*(q-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => n),Nat.mul_comm]
    exact Finset.sum_range_id_mul_two q
  have hd : a-g=g*(q-1) := by rw [Nat.mul_sub_left_distrib,Nat.mul_one,hA]
  rw [hsum,hd]
  calc
    2*(g*(g*(∑ i : Fin q, i.val))) = g*g*(2*(∑ i : Fin q, i.val)) := by ring
    _ = a*(g*(q-1)) := by rw [ht,← hA]; ring

/-- Exact signed moment for the actual cyclic labels used in V.6, not for
the enlarged set of all possible raw residues. -/
theorem actual_weighted_orbit_mean_0027 (a h : ℕ) (ha : 0<a) (A Q Z : ℤ) :
    2*(∑ i : Fin a, (
        A*((((i.val+1)*h)%a:ℕ):ℤ)+
        Q*((((((i.val+1)*h)%a)+h)%a:ℕ):ℤ)+
        Z*((((((i.val+1)*h)%a)+2*h)%a:ℕ):ℤ))) =
      (a:ℤ)*(A+Q+Z)*((a:ℤ)-Nat.gcd a h) := by
  have hga := Nat.le_of_dvd ha (Nat.gcd_dvd_left a h)
  have ht (j : ℕ) : 2*(∑ i : Fin a, ((((i.val+j)*h)%a:ℕ):ℤ)) =
      (a:ℤ)*((a:ℤ)-Nat.gcd a h) := by
    have v := congrArg (fun x : ℕ => (x:ℤ)) (actual_orbit_sum_twice_0027 a h j ha)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_sub hga] using v
  have hh (i : Fin a) (j : ℕ) :
      ((((i.val+1)*h)%a)+j*h)%a = ((i.val+(1+j))*h)%a := by
    rw [Nat.mod_add_mod]
    congr 1
    ring
  have hh₁ (i : Fin a) : ((((i.val+1)*h)%a)+h)%a=((i.val+2)*h)%a := by
    simpa only [Nat.one_mul] using hh i 1
  have hh₂ (i : Fin a) : ((((i.val+1)*h)%a)+2*h)%a=((i.val+3)*h)%a := hh i 2
  simp only [hh₁,hh₂]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  calc
    _ = A*(2*(∑ i : Fin a, ((((i.val+1)*h)%a:ℕ):ℤ))) +
        Q*(2*(∑ i : Fin a, ((((i.val+2)*h)%a:ℕ):ℤ))) +
        Z*(2*(∑ i : Fin a, ((((i.val+3)*h)%a:ℕ):ℤ))) := by ring
    _ = _ := by rw [ht,ht,ht]; ring

#print axioms actual_orbit_sum_twice_0027
#print axioms actual_weighted_orbit_mean_0027
end RectangularH3.V21Windows
