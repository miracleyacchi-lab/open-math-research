import SplitOneWaste

namespace RectangularH3.Contact
open MvPolynomial
open scoped Matrix

variable {K I J T : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype J] [Fintype T]

/-- Normalized limiting assigned columns: a variable below a
column's own pivot has positive order after dividing by its scale. -/
noncomputable def splitNormalized (grade : T → ℕ) (pivot : J → ℕ)
    (C : I → J → T → K) : Matrix I J (MvPolynomial Unit K) :=
  fun i j => ∑ k, MvPolynomial.C (C i j k) * X () ^ (pivot j - grade k)

omit [Infinite K] [Fintype I] [Fintype J] in
theorem splitNormalized_eval_zero (grade : T → ℕ) (pivot : J → ℕ)
    (C : I → J → T → K)
    (htri : ∀ i j k, pivot j < grade k → C i j k = 0) :
    (splitNormalized grade pivot C).map (eval (fun _ => 0)) =
      (fun i j => ∑ k, if grade k = pivot j then C i j k else 0) := by
  classical
  ext i j
  simp only [Matrix.map_apply,splitNormalized,map_sum,map_mul,eval_C,map_pow,eval_X]
  apply Finset.sum_congr rfl
  intro k _
  rcases lt_trichotomy (grade k) (pivot j) with h|h|h
  · simp [Nat.sub_ne_zero_of_lt h,h.ne]
  · simp [h]
  · simp [htri i j k h]

def splitActual (grade : T → ℕ) (H : ℕ)
    (C : I → J → T → K) (s : K) : Matrix I J K :=
  fun i j => ∑ k, C i j k * s ^ (H - grade k)

omit [Infinite K] [Fintype I] [Fintype J] in
theorem splitNormal_factor (grade : T → ℕ) (pivot : J → ℕ) (H : ℕ)
    (C : I → J → T → K)
    (htri : ∀ i j k, pivot j < grade k → C i j k = 0)
    (hb : ∀ j, pivot j ≤ H) (s : K) (i : I) (j : J) :
    splitActual grade H C s i j =
      (splitNormalized grade pivot C).map (eval (fun _ => s)) i j *
        s ^ (H - pivot j) := by
  classical
  simp only [splitActual,Matrix.map_apply,splitNormalized,map_sum,map_mul,eval_C,map_pow,
    eval_X, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : pivot j < grade k
  · simp [htri i j k h]
  · rw [mul_assoc,← pow_add]
    congr 2
    have := hb j
    omega

/-- G67 §4 coefficient recovery via a single scaling parameter.
Unique top grade is not required; in particular the final two labels
may share their grade and the prescribed color. Intersect the nonempty
rank open with s≠0 so the actual (unrescaled) columns have full rank. -/
theorem split_full_from_assigned (grade : T → ℕ) (pivot : J → ℕ) (H : ℕ)
    (C : I → J → T → K)
    (htri : ∀ i j k, pivot j < grade k → C i j k = 0)
    (hb : ∀ j, pivot j ≤ H)
    (hassigned : Function.Surjective
      (show Matrix I J K from fun i j => ∑ k, if grade k = pivot j then C i j k else 0).mulVec) :
    ∃ s : K, s ≠ 0 ∧ Function.Surjective (splitActual grade H C s).mulVec := by
  classical
  have ho := generic_surjective (splitNormalized grade pivot C)
    ⟨fun _ => 0,by rwa [splitNormalized_eval_zero grade pivot C htri]⟩
  have hne : Generic (fun x : Unit → K => x () ≠ 0) :=
    ⟨X (),X_ne_zero _,fun x hx => by simpa using hx⟩
  obtain ⟨x,hx,hn⟩ := (ho.and hne).nonempty
  refine ⟨x (),hn,?_⟩
  intro v
  obtain ⟨u,hu⟩ := hx v
  refine ⟨fun j => u j / x () ^ (H - pivot j),?_⟩
  funext i
  have hi := congrFun hu i
  rw [← hi]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [splitNormal_factor grade pivot H C htri hb]
  rw [mul_assoc,mul_comm (x () ^ (H - pivot j)),div_mul_cancel₀ _ (pow_ne_zero _ hn)]
 
#print axioms split_full_from_assigned
end RectangularH3.Contact
