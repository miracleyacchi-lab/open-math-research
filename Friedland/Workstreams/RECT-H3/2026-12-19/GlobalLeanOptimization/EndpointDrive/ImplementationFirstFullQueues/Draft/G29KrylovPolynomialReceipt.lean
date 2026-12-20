import G29KrylovTemporalDigits
import G29KrylovBezout
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod

namespace RectangularH3.Krylov
open Polynomial Finset Matrix
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev modPoly (X : ℕ[X]) : (ZMod 1009)[X] := X.map (Nat.castRingHom (ZMod 1009))

private theorem bounded_product_coeff (A B : ℕ[X]) (k bound : ℕ)
    (ha : ∀ i, A.coeff i≤bound) (hb : ∀ i, B.coeff i≤bound) :
    (A*B).coeff k ≤ (k+1)*(bound*bound) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => A.coeff i * B.coeff j)]
  exact (Finset.sum_le_sum (fun i _ => Nat.mul_le_mul (ha i) (hb (k-i)))).trans_eq (by simp)

private theorem poly_receipt_pade {n : ℕ} (hn : n≤2208)
    (Q S P C : ℕ[X])
    (hQ : ∀ i, Q.coeff i≤1008) (hS : ∀ i, S.coeff i≤1008)
    (hP : ∀ i, P.coeff i≤1008) (hC : ∀ i, C.coeff i≤2^24-1)
    (he : (Q.eval (2^40) * S.eval (2^40)) % (2^40)^(2*n) =
      (P.eval (2^40)+1009*C.eval (2^40)) % (2^40)^(2*n)) :
    Polynomial.X^(2*n) ∣ (modPoly Q*modPoly S-modPoly P) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  have hA (k : ℕ) (hk : k<2*n) : (Q*S).coeff k < 2^40 := by
    have h := bounded_product_coeff Q S k 1008 hQ hS
    omega
  have hR (k : ℕ) (_hk : k<2*n) : P.coeff k+1009*C.coeff k<2^40 := by
    have hh := Nat.add_le_add (hP k) (Nat.mul_le_mul_left 1009 (hC k))
    omega
  have hp := prefix_coeff_mod_of_packed_eval (m:=2*n) (p:=1009)
    (by decide : 0<(2:ℕ)^40) (Q*S) P C hA hR (by simpa using he) i hi
  rw [Polynomial.map_mul] at hp
  rw [coeff_sub]
  exact sub_eq_zero.mpr hp

private theorem poly_receipt_bezout {n : ℕ} (hn : n≤2208)
    (U Q V P C : ℕ[X])
    (hU : ∀ i, U.coeff i≤1008) (hQ : ∀ i, Q.coeff i≤1008)
    (hV : ∀ i, V.coeff i≤1008) (hP : ∀ i, P.coeff i≤1008)
    (hdA : (U*Q+V*P).natDegree<2*n)
    (hC : ∀ i, C.coeff i≤2^24-1)
    (he : U.eval (2^40)*Q.eval (2^40)+V.eval (2^40)*P.eval (2^40)=
      1+1009*C.eval (2^40)) :
    modPoly U*modPoly Q+modPoly V*modPoly P=1 := by
  let A := U*Q+V*P
  have hn' : 0<2*n := lt_of_le_of_lt (Nat.zero_le _) hdA
  have hA (k : ℕ) (hk : k<2*n) : A.coeff k<2^40 := by
    have h := bounded_product_coeff U Q k 1008 hU hQ
    have hv := bounded_product_coeff V P k 1008 hV hP
    rw [show A.coeff k=(U*Q).coeff k+(V*P).coeff k by simp [A]]
    omega
  have hR (k : ℕ) (_hk : k<2*n) : (1 : ℕ[X]).coeff k+1009*C.coeff k<2^40 := by
    rw [coeff_one]
    split <;> have := hC k <;> omega
  have heq : A.eval (2^40) % (2^40)^(2*n) =
      ((1 : ℕ[X]).eval (2^40)+1009*C.eval (2^40)) % (2^40)^(2*n) := by
    simp only [A, eval_add, eval_mul, eval_one]
    exact congrArg (fun x : ℕ => x%(2^40)^(2*n)) he
  have hmod : modPoly A = 1 := by
    ext k
    by_cases hk : k<2*n
    · have h := prefix_coeff_mod_of_packed_eval (m:=2*n) (p:=1009)
        (by decide : 0<(2:ℕ)^40) A 1 C hA hR heq k hk
      simpa using h
    · have h : A.coeff k=0 := coeff_eq_zero_of_natDegree_lt (hdA.trans_le (Nat.le_of_not_gt hk))
      have hk0 : k≠0 := by omega
      simp [modPoly,h, coeff_one, hk0]
  simpa only [A,Polynomial.map_add,Polynomial.map_mul] using hmod

/-- The packed evaluator checks products of integer polynomials; only their
finite-field coefficients are used by the Krylov soundness theorem. -/
theorem det_of_temporal_polynomial_receipts {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 1009))
    (u v : Fin n → ZMod 1009) (s : ℕ → ZMod 1009)
    (U Q V P S Cpade Cbez : ℕ[X])
    (hn : n≤2208) (hm : ∀ k<2*n, s k=moments N u v k)
    (hS : modPoly S = trunc s (2*n))
    (hdegQ : (modPoly Q).natDegree=n) (hdegP : (modPoly P).natDegree<n)
    (hdegB : (U*Q+V*P).natDegree<2*n)
    (hu : ∀ i, U.coeff i≤1008) (hq : ∀ i, Q.coeff i≤1008)
    (hv : ∀ i, V.coeff i≤1008) (hp : ∀ i, P.coeff i≤1008)
    (hs : ∀ i, S.coeff i≤1008) (hcp : ∀ i, Cpade.coeff i≤2^24-1)
    (hcb : ∀ i, Cbez.coeff i≤2^24-1)
    (ep : (Q.eval (2^40)*S.eval (2^40)) % (2^40)^(2*n) =
      (P.eval (2^40)+1009*Cpade.eval (2^40)) % (2^40)^(2*n))
    (eb : U.eval (2^40)*Q.eval (2^40)+V.eval (2^40)*P.eval (2^40)=
      1+1009*Cbez.eval (2^40)) : N.det≠0 := by
  apply det_ne_zero_of_checked_moments N u v s (modPoly P) (modPoly Q) (modPoly U) (modPoly V)
    hm hdegQ hdegP
  · rw [← hS]
    exact poly_receipt_pade hn Q S P Cpade hq hs hp hcp ep
  · exact poly_receipt_bezout hn U Q V P Cbez hu hq hv hp hdegB hcb eb

#print axioms det_of_temporal_polynomial_receipts
end
end RectangularH3.Krylov
