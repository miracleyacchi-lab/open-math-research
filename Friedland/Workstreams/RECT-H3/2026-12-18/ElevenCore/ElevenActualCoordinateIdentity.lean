import ElevenCoordinateTransport

namespace RectangularH3.ElevenCore
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem actual_incidence_coordinate
    (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (d : GlobalVariation (V := V) n r)
    (s t : I) (j : Fin (r s))
    {L : Type*} (e : Basis L ℂ (V t)) (l : L) :
    e.coord l (globalIncidenceDifferential n r F a b d s j t) =
      (∑ u : Fin 8, ∑ w : Fin (n s),
        e.coord l (d.1 (blockInsert n s (Pi.single (u,w) 1)) t) *
          a s j u * b s j w) +
      (∑ u : Fin 8, ∑ w : Fin (n t),
        e.coord l (F t (Pi.single (u,w) 1)) *
          a s j u * (d.2 s j).2 t w) +
      e.coord l (F t ((blockInsert n s
        (pureCoordinates (d.2 s j).1 (b s j))) t)) := by
  classical
  let G : Ambient (n s) →ₗ[ℂ] V t :=
    (LinearMap.proj t).comp (d.1.comp (blockInsert n s))
  have hG := incidence_basis_coordinate e l G (a s j) (b s j)
  have hF := incidence_basis_coordinate e l (F t) (a s j) ((d.2 s j).2 t)
  change e.coord l (G (pureCoordinates (a s j) (b s j)) +
    F t ((blockInsert n s (pureCoordinates (d.2 s j).1 (b s j))) t +
      pureCoordinates (a s j) ((d.2 s j).2 t))) = _
  rw [map_add, map_add, map_add, hG, hF]
  simp only [G, LinearMap.comp_apply, LinearMap.proj_apply]
  ring

theorem actual_incidence_off_diagonal_coordinate
    (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (d : GlobalVariation (V := V) n r)
    (s t : I) (hst : t ≠ s) (j : Fin (r s))
    {L : Type*} (e : Basis L ℂ (V t)) (l : L) :
    e.coord l (globalIncidenceDifferential n r F a b d s j t) =
      (∑ u : Fin 8, ∑ w : Fin (n s),
        e.coord l (d.1 (blockInsert n s (Pi.single (u,w) 1)) t) *
          a s j u * b s j w) +
      (∑ u : Fin 8, ∑ w : Fin (n t),
        e.coord l (F t (Pi.single (u,w) 1)) *
          a s j u * (d.2 s j).2 t w) := by
  rw [actual_incidence_coordinate n r F a b d s t j e l]
  simp [blockInsert, Pi.single_eq_of_ne hst]

#print axioms actual_incidence_coordinate
#print axioms actual_incidence_off_diagonal_coordinate

end RectangularH3.ElevenCore
