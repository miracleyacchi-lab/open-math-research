import WideExternalRelation94

/-! MULTICAST §5, DEEP_CLUSTER §4, constant-ratio branch.
A constant relation among the actual exterior contractions is a relation
among the matrices; solving out one matrix charges a second owner group
to the same pivot. -/
namespace RectangularH3.FortyEight.Wide67
open Module
noncomputable section
variable {a b N : ℕ} {J : Type} [Fintype J]

def exteriorContract95 (F : Pair31 a b) (j : Fin b) : (Fin a → ℂ) →ₗ[ℂ] ℂ :=
  ∑ k, (F j k) • LinearMap.proj k

theorem constant_exterior95 (x : Fin N → Fin a → ℂ)
    (hx : Submodule.span ℂ (Set.range x) = ⊤)
    (F : J → Pair31 a b) (coeff : J → ℂ)
    (rel : ∀ (i : Fin N) (j : Fin b), ∑ t, coeff t * exteriorContract95 (F t) j (x i) = 0) :
    ∑ t, coeff t • F t = 0 := by
  funext j k
  let g : (Fin a → ℂ) →ₗ[ℂ] ℂ := ∑ t, coeff t • exteriorContract95 (F t) j
  have hker : Submodule.span ℂ (Set.range x) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change g (x i) = 0
    simpa [g, LinearMap.sum_apply, smul_eq_mul] using rel i j
  have hv : (Pi.single k 1 : Fin a → ℂ) ∈ LinearMap.ker g :=
    hker (by rw [hx]; exact Submodule.mem_top)
  change g (Pi.single k 1) = 0 at hv
  simpa [g, exteriorContract95, LinearMap.sum_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq] using hv

theorem constant_pivot_on_second95 {V : Type} [AddCommGroup V] [Module ℂ V]
    (F : J → V →ₗ[ℂ] ℂ) (coeff : J → ℂ) (p : J) (hp : coeff p ≠ 0)
    (rel : ∑ t, coeff t • F t = 0) (S : Submodule ℂ V)
    (h : ∀ z ∈ S, ∀ t ≠ p, F t z = 0) :
    ∀ z ∈ S, F p z = 0 := by
  intro z hz
  have hr := congrArg (fun G : V →ₗ[ℂ] ℂ => G z) rel
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hr
  rw [Finset.sum_eq_single p] at hr
  · exact (mul_eq_zero.mp hr).resolve_left hp
  · intro t _ htp
    rw [h z hz t htp, mul_zero]
  · simp

theorem constant_freedom_gate95 {N E f L m K : ℕ}
    (hf : E + m*L + K + 2 < f) (hn : m*L + K + 1 ≤ N) :
    N + E + 1 - f ≤ N - m*L - K - 1 := by omega

/-- Genuine fixed radial labels left after removing exterior labels, the two
owner groups, and the single centre. No disjointness is assumed, so this
is the lower bound usable in the constant-ratio charge. -/
theorem two_owner_fixed_occupancy95 {r s : ℕ}
    (exterior A B : Finset (Fin r)) (e : Fin r)
    (he : exterior.card = N) (ha : A.card ≤ s) (hb : B.card ≤ s) :
    r - N - 2*s - 1 ≤ (Finset.univ \ (exterior ∪ A ∪ B ∪ {e})).card := by
  let U := exterior ∪ A ∪ B ∪ {e}
  change _ ≤ (Finset.univ \ U).card
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
  have h₁ := Finset.card_union_le exterior A
  have h₂ := Finset.card_union_le (exterior ∪ A) B
  have h₃ := Finset.card_union_le (exterior ∪ A ∪ B) ({e} : Finset (Fin r))
  rw [Finset.card_singleton] at h₃
  change U.card ≤ (exterior ∪ A ∪ B).card + 1 at h₃
  omega

#print axioms two_owner_fixed_occupancy95
#print axioms constant_exterior95
#print axioms constant_pivot_on_second95
#print axioms constant_freedom_gate95
end
end RectangularH3.FortyEight.Wide67
