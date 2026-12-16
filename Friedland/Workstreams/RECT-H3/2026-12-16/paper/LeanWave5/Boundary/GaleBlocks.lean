import GaleCells
import GaleOwners

/-! Exact disjoint/sparse block composition. The blocks may overlap in
labels if their local relation equations and label coverage support it.
Each local witness uses actual pairs; one common pair list works. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {R A B T : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype T]
variable {U J : T → Type*} [∀ t, Fintype (U t)] [∀ t, Fintype (J t)]

theorem common_gale_blocks (s : ∀ t, U t ↪ R) (M : ∀ t, J t → U t → ℂ)
    (L : (Σ t, J t) → R → ℂ)
    (hlocal : ∀ t, ∃ x : R → A → ℂ, ∃ y : R → B → ℂ, GaleDirect (s t) (M t) x y)
    (hM : ∀ t j u, L ⟨t,j⟩ (s t u) = M t j u)
    (hzero : ∀ t j p, p ∉ Set.range (s t) → L ⟨t,j⟩ p = 0)
    (hcov : ∀ p : R, ∃ t, p ∈ Set.range (s t)) :
    ∃ x : R → A → ℂ, ∃ y : R → B → ℂ, GaleDirect id L x y := by
  classical
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hOpen (t : T) := generic_gale (s t) (M t) (hlocal t)
  obtain ⟨z,hz⟩ := (Contact.generic_forall hOpen).nonempty
  let x (p : R) (i : A) := z (p,.inl i)
  let y (p : R) (j : B) := z (p,.inr j)
  refine ⟨x,y,?_⟩
  intro F hF hsum p
  obtain ⟨t,u,rfl⟩ := hcov p
  have hh (j : J t) (k : B) (i : A) :
      ∑ u, M t j u * F (s t u) k i = 0 := by
    refine Eq.trans ?_ (hsum ⟨t,j⟩ k i)
    apply Fintype.sum_of_injective (s t) (s t).injective
    · intro p hp
      rw [hzero t j p hp,zero_mul]
    · intro u
      rw [hM t j u]
  exact hz t (fun u => F (s t u)) (fun u => hF (s t u)) hh u

variable {a b c r : ℕ} [DecidableEq T] [∀ t, DecidableEq (J t)]

theorem grid_of_gale_blocks (e : Fin c ⊕ (Σ t, J t) ≃ Fin r)
    (w : (Σ t, J t) → Fin c → ℂ)
    (s : ∀ t, U t ↪ Fin r) (M : ∀ t, J t → U t → ℂ)
    (hlocal : ∀ t, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      GaleDirect (s t) (M t) x y)
    (hM : ∀ t j u, ownerRelation e w ⟨t,j⟩ (s t u) = M t j u)
    (hzero : ∀ t j p, p ∉ Set.range (s t) → ownerRelation e w ⟨t,j⟩ p = 0)
    (hcov : ∀ p : Fin r, ∃ t, p ∈ Set.range (s t)) :
    GridSpan a b c r := by
  obtain ⟨x,y,h⟩ := common_gale_blocks s M (ownerRelation e w) hlocal hM hzero hcov
  exact grid_of_complex (owner_span e w x y h)

#print axioms common_gale_blocks
#print axioms grid_of_gale_blocks
end
end RectangularH3.Gale
