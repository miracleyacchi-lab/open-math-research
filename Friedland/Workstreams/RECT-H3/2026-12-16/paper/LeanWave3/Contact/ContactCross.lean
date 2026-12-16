import ContactQuotient

/-! CROSS_LIFTS §2: actual marked columns lifted to the common
coordinate-pair domain. The cross-cell constraint is derived from
literal matrix entries, not inserted as an extra hypothesis. -/

namespace RectangularH3.Contact
variable {K A B T : Type*} [Field K] [Fintype T] [DecidableEq T]
  [DecidableEq A] [DecidableEq B]

def crossLift (d : T ↪ A) (e : T ↪ B) (i : T)
    (u : T → K) (v : T → K) : A × B → K :=
  fun (a,b) => ∑ j : T, ((if a = d j ∧ b = e i then u j else 0) +
      (if a = d i ∧ b = e j then v j else 0))

theorem crossLift_entry (d : T ↪ A) (e : T ↪ B)
    (u v : T → T → K) (i j k : T) :
    crossLift d e k (u k) (v k) (d j,e i) =
      (if i = k then u k j else 0) + (if j = k then v k i else 0) := by
  classical
  simp only [crossLift, d.injective.eq_iff, e.injective.eq_iff, Finset.sum_add_distrib]
  congr 1
  · by_cases h : i = k <;> simp [h]
  · by_cases h : j = k <;> simp [h]

theorem crossLift_cancel (d : T ↪ A) (e : T ↪ B)
    (u v : T → T → K)
    (h : ∑ k, crossLift d e k (u k) (v k) = 0) :
    ∀ i j, u i j + v j i = 0 := by
  intro i j
  have hh := congrFun h (d j,e i)
  simpa [Finset.sum_apply,crossLift_entry,Finset.sum_add_distrib] using hh

/-- The contact kernel at each mark detects all coefficients of one
and the same arm. This suffices for directness of these cross-supported
lifts, even though the other arm might have a kernel. -/
theorem crossLift_direct (d : T ↪ A) (e : T ↪ B) (u v : T → T → K)
    {V : T → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (Q : ∀ i, (T → K) × (T → K) →ₗ[K] V i)
    (hk : ∀ i, Q i (u i,v i) = 0)
    (h : ∑ k, crossLift d e k (u k) (v k) = 0)
    (detect : (∀ i x y, Q i (x,y) = 0 → x = 0) ∨
      (∀ i x y, Q i (x,y) = 0 → y = 0)) :
    u = 0 ∧ v = 0 := by
  have hc := crossLift_cancel d e u v h
  rcases detect with h₁|h₂
  · have hu : u = 0 := funext fun i => h₁ i _ _ (hk i)
    subst u
    exact ⟨rfl,funext fun j => funext fun i => by simpa using hc i j⟩
  · have hv : v = 0 := funext fun i => h₂ i _ _ (hk i)
    subst v
    exact ⟨funext (fun i => funext fun j => by simpa using hc i j),rfl⟩

#print axioms crossLift_direct
end RectangularH3.Contact

namespace RectangularH3.Contact

/-- The stopped-greedy CROSS_LIFTS argument, after testing rank-two
forms: each coordinate minor vanishing on the marks vanishes everywhere. -/
theorem crossLift_zero_arm
    {K X Y I R : Type*} [Field K]
    (x : R → X) (y : R → Y)
    (A : X → I → K) (C : Y → I → K)
    (test : ∀ (a b : X → K) (c d : Y → K),
      (∀ r, a (x r) * c (y r) = b (x r) * d (y r)) →
      ∀ u v, a u * c v = b u * d v)
    (stop : ∀ r i j, A (x r) i * C (y r) j = A (x r) j * C (y r) i)
    (notLine : ∀ z : I → K, z ≠ 0 →
      ¬ ((∀ u, ∃ s : K, A u = s • z) ∧ (∀ v, ∃ s : K, C v = s • z))) :
    (∀ u, A u = 0) ∨ (∀ v, C v = 0) := by
  classical
  have hm (u : X) (v : Y) (i j : I) :
      A u i * C v j = A u j * C v i :=
    test (fun p => A p i) (fun p => A p j) (fun p => C p j)
      (fun p => C p i) (fun r => stop r i j) u v
  have line (p q : I → K) (hp : p ≠ 0)
      (h : ∀ i j, p i * q j = p j * q i) : ∃ s : K, q = s • p := by
    have hne : ∃ i, p i ≠ 0 := by
      by_contra! hh
      exact hp (funext hh)
    obtain ⟨i,hi⟩ := hne
    refine ⟨q i / p i,funext fun j => ?_⟩
    change q j = q i / p i * p j
    calc
      q j = (p j * q i) / p i := (eq_div_iff hi).2 (by rw [mul_comm (q j),h i j])
      _ = q i / p i * p j := by rw [div_mul_eq_mul_div, mul_comm (q i)]
  by_cases ha : ∀ u, A u = 0
  · exact Or.inl ha
  by_cases hc : ∀ v, C v = 0
  · exact Or.inr hc
  push Not at ha hc
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hc
  exfalso
  apply notLine (C v) hv
  refine ⟨fun u' => line _ _ hv (fun i j => by simpa only [mul_comm] using hm u' v j i), ?_⟩
  intro v'
  obtain ⟨s,hs⟩ := line _ _ hu (hm u v')
  obtain ⟨t,ht⟩ := line (C v) (A u) hv (fun i j => by rw [mul_comm (C v i),mul_comm (C v j),hm u v j i])
  exact ⟨s*t,by rw [hs,ht,smul_smul]⟩

#print axioms crossLift_zero_arm
end RectangularH3.Contact
