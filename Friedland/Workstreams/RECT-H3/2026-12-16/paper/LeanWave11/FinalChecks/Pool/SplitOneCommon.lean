import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import ContactFresh

namespace RectangularH3.Contact
open Module
variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup E] [Module K E]

/-- Several private owner outputs and a literal single common receiver.
One owner's residual hyperplane and one freely projected exterior row
suffice; no independence among different owners' residuals is used. -/
theorem pool_one_common {I : Type*} [Fintype I] {U : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (P L : ∀ i, U i →ₗ[K] V) (hP : ∀ i, Function.Surjective (P i))
    (j : I) (Q : E →ₗ[K] V) (hQ : Function.Surjective Q)
    (hR : finrank K ((LinearMap.ker (P j)).map (L j)) + 1 = finrank K V) :
    ∃ e : E, Function.Surjective (fun p : (∀ i, U i) × K =>
      ((fun i => P i (p.1 i)), (∑ i, L i (p.1 i)) + p.2 • Q e)) := by
  classical
  let R := (LinearMap.ker (P j)).map (L j)
  have hne : R ≠ ⊤ := by
    intro hh
    change finrank K R + 1 = finrank K V at hR
    rw [hh,finrank_top] at hR
    omega
  obtain ⟨v,hv⟩ : ∃ v, v ∉ R := by
    by_contra! hp
    exact hne (top_unique (fun x _ => hp x))
  obtain ⟨e,he⟩ := hQ v
  refine ⟨e,?_⟩
  rintro ⟨a,b⟩
  choose u hu using fun i => hP i (a i)
  have htop : R ⊔ K ∙ v = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hv]
    exact hR
  have hb : b - ∑ i, L i (u i) ∈ R ⊔ K ∙ v := by rw [htop]; trivial
  obtain ⟨r,hr,w,hw,hEq⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨z,hz,rfl⟩ : ∃ z ∈ LinearMap.ker (P j), L j z = r := hr
  let z' : ∀ i, U i := Function.update 0 j z
  have hzj : z' j = z := by simp [z']
  have hzi (i : I) (hi : i ≠ j) : z' i = 0 := by simp [z',Function.update_of_ne hi]
  refine ⟨⟨fun i => u i + z' i,c⟩,?_⟩
  apply Prod.ext
  · funext i
    change P i (u i + z' i) = a i
    rw [map_add,hu]
    by_cases hh : i=j
    · subst i; rw [hzj,LinearMap.mem_ker.mp hz,add_zero]
    · rw [hzi i hh,map_zero,add_zero]
  · change (∑ i, L i (u i + z' i)) + c • Q e = b
    simp only [map_add,Finset.sum_add_distrib]
    have hlast : (∑ i, L i (z' i)) = L j z := by
      rw [Finset.sum_eq_single j]
      · rw [hzj]
      · intro i _ hi; rw [hzi i hi,map_zero]
      · simp
    rw [hlast,he,hc,add_assoc,hEq]
    abel

#print axioms pool_one_common
end RectangularH3.Contact
