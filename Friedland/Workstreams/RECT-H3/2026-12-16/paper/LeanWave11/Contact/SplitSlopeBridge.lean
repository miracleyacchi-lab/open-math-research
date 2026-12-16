import SplitAssignedBridge

namespace RectangularH3.Contact
open MvPolynomial
open scoped Matrix

variable {K I J T : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype J] [Fintype T] [DecidableEq T]

noncomputable def slopeDen (g : T → ℕ) (k : T) : MvPolynomial Unit K := 1 - X () ^ g k

noncomputable def slopeClear (g : T → ℕ) (A B : I → J → T → K) :
    Matrix I J (MvPolynomial Unit K) :=
  fun i j => ∑ k, (C (A i j k) - C (B i j k) * X () ^ g k) *
    ∏ r ∈ Finset.univ.erase k, slopeDen g r

def slopeActual (g : T → ℕ) (A B : I → J → T → K) (s : K) : Matrix I J K :=
  fun i j => ∑ k, (A i j k - B i j k * s ^ g k) / (1 - s ^ g k)

omit [Infinite K] [Fintype I] [Fintype J] in
theorem slopeClear_zero (g : T → ℕ) (A B : I → J → T → K) (hg : ∀ k, g k ≠ 0) :
    (slopeClear g A B).map (eval (fun _ => 0)) = (fun i j => ∑ k, A i j k) := by
  classical
  ext i j
  simp [Matrix.map_apply,slopeClear,slopeDen,hg]

omit [Infinite K] [Fintype I] [Fintype J] in
theorem slopeClear_scale (g : T → ℕ) (A B : I → J → T → K) (s : K)
    (hd : ∀ k, 1 - s ^ g k ≠ 0) :
    (slopeClear g A B).map (eval (fun _ => s)) =
      (∏ r, (1 - s ^ g r)) • slopeActual g A B s := by
  classical
  ext i j
  simp only [slopeClear,slopeActual,Matrix.map_apply,map_sum,map_mul,map_sub,eval_C,map_pow,
    eval_X,map_prod,slopeDen,map_one,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  rw [mul_assoc, mul_comm (1 - s ^ g k),div_mul_cancel₀ _ (hd k),mul_comm]

/-- Exact rational slope expressions retain full rank from the
τ=0 assigned limit, with τ≠0 and all denominators nonzero. Constant
terms can be encoded as A=B in any positive-gap summand. -/
theorem slope_full_from_limit (g : T → ℕ) (A B : I → J → T → K)
    (hg : ∀ k, g k ≠ 0)
    (hlimit : Function.Surjective
      (show Matrix I J K from fun i j => ∑ k, A i j k).mulVec) :
    ∃ s : K, s ≠ 0 ∧ (∀ k, 1-s^g k ≠ 0) ∧ Function.Surjective (slopeActual g A B s).mulVec := by
  classical
  have hs := generic_surjective (slopeClear g A B)
    ⟨fun _ => 0,by rwa [slopeClear_zero g A B hg]⟩
  have hne : Generic (fun x : Unit → K => x () ≠ 0) :=
    ⟨X (),X_ne_zero _,fun x hx => by simpa using hx⟩
  have hden : Generic (fun x : Unit → K => ∀ k, 1-x ()^g k ≠ 0) := by
    apply generic_forall
    intro k
    have hh : eval (fun _ : Unit => (0 : K)) (slopeDen g k) = 1 := by simp [slopeDen,hg]
    refine ⟨slopeDen g k,fun he => ?_,fun x hx => by simpa [slopeDen] using hx⟩
    rw [he,map_zero] at hh
    exact zero_ne_one hh
  obtain ⟨z,hz,hn,hD⟩ := (hs.and (hne.and hden)).nonempty
  refine ⟨z (),hn,hD,?_⟩
  rw [slopeClear_scale g A B _ hD] at hz
  intro v
  obtain ⟨w,hw⟩ := hz v
  rw [Matrix.smul_mulVec] at hw
  exact ⟨(∏ r, (1-z ()^g r)) • w,by rw [Matrix.mulVec_smul,hw]⟩

#print axioms slope_full_from_limit
end RectangularH3.Contact
