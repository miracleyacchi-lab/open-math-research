import ContactCross

/-! Private cells in the normalized marked pair tangent domain.
The diagonal radial is allowed in the sum and then eliminated by gauge. -/

namespace RectangularH3.Contact

variable {K A B T : Type*} [Field K] [Fintype T] 
  [DecidableEq A] [DecidableEq B]

def fullLift (d : T ↪ A) (e : T ↪ B) (i : T) (u : A → K) (v : B → K) :
    A × B → K := fun (a,b) => (if b = e i then u a else 0) +
      (if a = d i then v b else 0)

theorem fullLift_entry (d : T ↪ A) (e : T ↪ B)
    (u : T → A → K) (v : T → B → K) (a : A) (b : B) :
    (∑ k, fullLift d e k (u k) (v k)) (a,b) =
      (∑ k, if b = e k then u k a else 0) +
      (∑ k, if a = d k then v k b else 0) := by
  simp [Finset.sum_apply,fullLift,Finset.sum_add_distrib]

theorem sum_mark {D : Type*} [DecidableEq D] (f : T ↪ D) (i : T) (w : T → K) :
    (∑ k, if f i = f k then w k else 0) = w i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; exact if_neg (fun h => hji (f.injective h).symm)
  · simp

theorem fullLift_private (d : T ↪ A) (e : T ↪ B)
    (u : T → A → K) (v : T → B → K)
    (h : ∀ a b, (∀ i, a ≠ d i ∨ b ≠ e i) →
      (∑ k, fullLift d e k (u k) (v k)) (a,b) = 0) :
    (∀ i a, a ∉ Set.range d → u i a = 0) ∧
      (∀ i b, b ∉ Set.range e → v i b = 0) := by
  constructor
  · intro i a ha
    have hn (j : T) : a ≠ d j := fun he => ha ⟨j,he.symm⟩
    have hh := h a (e i) (fun j => Or.inl (hn j))
    rw [fullLift_entry] at hh
    simpa [hn,sum_mark] using hh
  · intro i b hb
    have hn (j : T) : b ≠ e j := fun he => hb ⟨j,he.symm⟩
    have hh := h (d i) b (fun j => Or.inr (hn j))
    rw [fullLift_entry] at hh
    simpa [hn,sum_mark] using hh

theorem fullLift_direct (d : T ↪ A) (e : T ↪ B)
    (u : T → A → K) (v : T → B → K)
    {V : T → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (Q : ∀ i, (A → K) × (B → K) →ₗ[K] V i)
    (hk : ∀ i, Q i (u i,v i) = 0)
    (hdiag : ∀ i, u i (d i) = 0 ∧ v i (e i) = 0)
    (h : ∀ a b, (∀ i, a ≠ d i ∨ b ≠ e i) →
      (∑ k, fullLift d e k (u k) (v k)) (a,b) = 0)
    (detect : (∀ i, (∀ a, a ∉ Set.range d → u i a = 0) →
      Q i (u i,v i) = 0 → u i = 0) ∨
      (∀ i, (∀ b, b ∉ Set.range e → v i b = 0) →
      Q i (u i,v i) = 0 → v i = 0)) :
    u = 0 ∧ v = 0 := by
  obtain ⟨hu,hv⟩ := fullLift_private d e u v h
  have hc (i j : T) (hne : i ≠ j) : u i (d j) + v j (e i) = 0 := by
    have hm := h (d j) (e i) (fun k => by
      by_cases hj : j = k
      · right
        exact fun he => hne ((e.injective he).trans hj.symm)
      · left
        exact fun he => hj (d.injective he))
    rw [fullLift_entry] at hm
    simpa [sum_mark] using hm
  rcases detect with h₁|h₂
  · have huz := funext fun i => h₁ i (hu i) (hk i)
    refine ⟨huz,funext fun i => funext fun b => ?_⟩
    by_cases hb : b ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hb
      by_cases hh : j = i
      · subst j; exact (hdiag i).2
      · simpa [huz] using hc j i hh
    · exact hv i b hb
  · have hvz := funext fun i => h₂ i (hv i) (hk i)
    refine ⟨funext fun i => funext fun a => ?_,hvz⟩
    by_cases ha : a ∈ Set.range d
    · obtain ⟨j,rfl⟩ := ha
      by_cases hh : i = j
      · subst j; exact (hdiag i).1
      · simpa [hvz] using hc i j hh
    · exact hu i a ha

#print axioms fullLift_direct
end RectangularH3.Contact
