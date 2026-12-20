import G29KrylovRecurrence
import Mathlib.Tactic.Ring

namespace RectangularH3.Krylov
open Matrix Polynomial Finset
open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- The scalar Wiedemann certificate is verified by polynomial identities. No
claim about a random choice of vectors or a generated recurrence is trusted. -/
theorem det_ne_zero_of_krylov_bezout
    (N : Matrix (Fin n) (Fin n) K) (u v : Fin n → K)
    (P Q U V : K[X])
    (hdegQ : Q.natDegree=n) (hdegP : P.natDegree<n)
    (hpade : X^(2*n) ∣ (Q * trunc (moments N u v) (2*n) - P))
    (hbez : U*Q+V*P=1) :
    N.det ≠ 0 := by
  by_cases hn : n=0
  · cases hn
    simp
  have hn' : 0<n := Nat.pos_of_ne_zero hn
  let S := trunc (moments N u v) (2*n)
  let R := N.charpoly.reverse
  obtain ⟨T,hdT,hT⟩ := charpoly_recurrence N u v hn'
  have hR0 : R≠0 := by
    intro h
    have hh := reverse_coeff_zero N
    change R.coeff 0 = 1 at hh
    simp [h] at hh
  have hRd : R.natDegree ≤ n := reverse_natDegree_le_dim N
  have hX : X^(2*n) ∣ (Q*T - R*P) := by
    have hA : X^(2*n) ∣ (R*(Q*S-P)) := dvd_mul_of_dvd_right hpade R
    have hB : X^(2*n) ∣ (Q*(R*S-T)) := dvd_mul_of_dvd_right hT Q
    have he : Q*T-R*P=R*(Q*S-P)-Q*(R*S-T) := by ring
    rw [he]
    exact dvd_sub hA hB
  have hQT : (Q*T).natDegree < 2*n := by
    have h := natDegree_mul_le (p:=Q) (q:=T)
    omega
  have hRP : (R*P).natDegree < 2*n := by
    have h := natDegree_mul_le (p:=R) (q:=P)
    omega
  have heq : Q*T=R*P := by
    by_contra hne
    have hd := natDegree_le_of_dvd hX (sub_ne_zero.mpr hne)
    have hh : 2*n ≤ (Q*T-R*P).natDegree := by simpa using hd
    have h := natDegree_sub_le (Q*T) (R*P)
    omega
  have hdiv : Q ∣ R := by
    refine ⟨R*U+V*T,?_⟩
    calc
      R = R*(U*Q+V*P) := by rw [hbez, mul_one]
      _ = Q*(R*U)+V*(R*P) := by ring
      _ = Q*(R*U+V*T) := by rw [← heq]; ring
  have hd := natDegree_le_of_dvd hdiv hR0
  exact det_ne_zero_of_reverse_degree N (by change R.natDegree=n; omega)

theorem trunc_congr_on {s t : ℕ → K} {m : ℕ} (h : ∀ i<m, s i=t i) :
    trunc s m = trunc t m := by
  ext i
  simp only [trunc_coeff]
  split
  · exact h i ‹_›
  · rfl

/-- Sequential validation need only provide equality of its checked moments
with the true Krylov sequence on the certified prefix. -/
theorem det_ne_zero_of_checked_moments
    (N : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) (s : ℕ → K)
    (P Q U V : K[X])
    (hm : ∀ i<2*n, s i=moments N u v i)
    (hdegQ : Q.natDegree=n) (hdegP : P.natDegree<n)
    (hpade : X^(2*n) ∣ (Q * trunc s (2*n) - P))
    (hbez : U*Q+V*P=1) : N.det≠0 :=
  det_ne_zero_of_krylov_bezout N u v P Q U V hdegQ hdegP
    ((trunc_congr_on hm) ▸ hpade) hbez

#print axioms det_ne_zero_of_krylov_bezout
#print axioms det_ne_zero_of_checked_moments
end
end RectangularH3.Krylov
