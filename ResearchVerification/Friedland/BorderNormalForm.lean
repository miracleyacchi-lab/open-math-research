import Mathlib

/-! Exact border conormal normal form. The old-old entries vanish and
the two long arms at the slice's own extra point are zero. The remaining
bilinear form is determined by two old covectors and one corner scalar,
exactly as in the universal width-two border proof. -/

namespace ResearchVerification.Friedland.BorderNormalForm

open scoped BigOperators

variable {K B : Type*} [Field K] [Fintype B]

abbrev Axis (B : Type*) := Fin 2 ⊕ B

def point (t : K) (Y : B → K) : Axis B → K
  | .inl i => if i=0 then 1 else t
  | .inr j => Y j

def leftArm (F : Axis B → Axis B → K) (z : Axis B → K) (j : Axis B) : K :=
  ∑ k, F j k * z k

def rightArm (F : Axis B → Axis B → K) (y : Axis B → K) (k : Axis B) : K :=
  ∑ j, F j k * y j

def eval (F : Axis B → Axis B → K) (y z : Axis B → K) : K :=
  ∑ j, ∑ k, F j k * y j * z k

/-- The head covector vanishing at (1,t), padded by zero on the old axis. -/
def head (t : K) : Axis B → K
  | .inl i => if i=0 then -t else 1
  | .inr _ => 0

/-- A padded old covector corrected to vanish at (1,t,Y). -/
def tail (Y p : B → K) : Axis B → K
  | .inl i => if i=0 then -(∑ j, p j * Y j) else 0
  | .inr j => p j

theorem head_at_point (t : K) (Y : B → K) :
    ∑ j, head (B:=B) t j * point t Y j = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, head, point]

theorem tail_at_point (t : K) (Y p : B → K) :
    ∑ j, tail Y p j * point t Y j = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, tail, point]

/-- Every actual border conormal slice has precisely the stated normal
form. This uses the actual old-old zero restriction, not a dimension count. -/
theorem normal_form (F : Axis B → Axis B → K) (t s : K) (Y Z : B → K)
    (hOld : ∀ j k : B, F (.inr j) (.inr k) = 0)
    (hL : ∀ j, leftArm F (point s Z) j = 0)
    (hR : ∀ k, rightArm F (point t Y) k = 0) :
    ∃ p q : B → K, ∃ c : K, ∀ j k,
      F j k = head t j * tail Z p k + tail Y q j * head s k +
        c * head t j * head s k := by
  let p : B → K := fun k => F (.inl 1) (.inr k)
  let q : B → K := fun j => F (.inr j) (.inl 1)
  let c : K := F (.inl 1) (.inl 1)
  have hp (k : B) : F (.inl 0) (.inr k) = -t * p k := by
    have h := hR (.inr k)
    simp [rightArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, hOld, p] at h ⊢
    linear_combination h
  have hq (j : B) : F (.inr j) (.inl 0) = -s * q j := by
    have h := hL (.inr j)
    simp [leftArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, hOld, q] at h ⊢
    linear_combination h
  have h10 : F (.inl 1) (.inl 0) = -(∑ k, p k*Z k) - c*s := by
    have h := hL (.inl 1)
    simp [leftArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, p, c] at h ⊢
    linear_combination h
  have h01 : F (.inl 0) (.inl 1) = -(∑ j, q j*Y j) - c*t := by
    have h := hR (.inl 1)
    simp [rightArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, q, c] at h ⊢
    linear_combination h
  have hsum : ∑ k, F (.inl 0) (.inr k) * Z k = -t * (∑ k, p k * Z k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp]
    ring
  have h00 : F (.inl 0) (.inl 0) =
      t*(∑ k, p k*Z k)+s*(∑ j, q j*Y j)+c*t*s := by
    have h := hL (.inl 0)
    simp only [leftArm, Fintype.sum_sum_type, Fin.sum_univ_two, point,
      Fin.isValue, ↓reduceIte, mul_one] at h
    rw [hsum, h01] at h
    linear_combination h
  refine ⟨p,q,c,?_⟩
  intro j k
  rcases j with j | j <;> rcases k with k | k
  · fin_cases j <;> fin_cases k <;>
      simp [head, tail, h00, h01, h10, c] <;> ring
  · fin_cases j <;> simp [head, tail, hp, p]
  · fin_cases k <;> simp [head, tail, hq, q]
  · simp [head, tail, hOld]

/-- At a second extra point, the normal form gives the exact difference
equation before any division by head slopes. -/
theorem evaluate_normal (F : Axis B → Axis B → K) (t s : K)
    (Y Z p q : B → K) (c : K)
    (h : ∀ j k, F j k = head t j * tail Z p k +
      tail Y q j * head s k + c * head t j * head s k)
    (t' s' : K) (Y' Z' : B → K) :
    eval F (point t' Y') (point s' Z') =
      (t'-t)*(∑ k, p k*(Z' k-Z k)) +
      (s'-s)*(∑ j, q j*(Y' j-Y j)) + c*(t'-t)*(s'-s) := by
  have hh (u v : K) (A : B → K) :
      (∑ j, head (B:=B) u j * point v A j) = v-u := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, head, point]
    ring
  have ht (u : K) (A p A' : B → K) :
      (∑ j, tail A p j * point u A' j) = ∑ j, p j*(A' j-A j) := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, tail, point, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have prodSum (f g : Axis B → K) :
      (∑ j, ∑ k, f j * g k * point t' Y' j * point s' Z' k) =
      (∑ j, f j*point t' Y' j)*(∑ k, g k*point s' Z' k) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have H :
      eval F (point t' Y') (point s' Z') =
      (∑ j, ∑ k, head t j * tail Z p k * point t' Y' j * point s' Z' k) +
      (∑ j, ∑ k, tail Y q j * head s k * point t' Y' j * point s' Z' k) +
      c*(∑ j, ∑ k, head t j * head s k * point t' Y' j * point s' Z' k) := by
    unfold eval
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [h]
    ring
  rw [H, prodSum, prodSum, prodSum, hh, ht, ht, hh, hh, hh]
  ring

#print axioms normal_form
#print axioms evaluate_normal

end ResearchVerification.Friedland.BorderNormalForm
