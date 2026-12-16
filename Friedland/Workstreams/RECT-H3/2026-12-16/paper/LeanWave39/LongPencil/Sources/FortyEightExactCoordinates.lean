import FortyEightPlaneChart
import FortyEightIncidence

/-! Exact coordinates for the moving tensor quotient.  The coefficient
and the whole preimage may vary together: only the chosen pivot set is fixed. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b d N ρ : ℕ}

def tensorFlat (a b : ℕ) : (Fin b → Fin a → ℂ) ≃ₗ[ℂ] (Fin b × Fin a → ℂ) :=
  (LinearEquiv.curry ℂ ℂ (Fin b) (Fin a)).symm

def tensorChart (t : Fin d ↪ Fin b × Fin a) (Y : Fin b × Fin a → Fin d → ℂ) :
    (Fin b → Fin a → ℂ) →ₗ[ℂ] (Fin b × Fin a → ℂ) :=
  (chartProjection t Y).comp (tensorFlat a b).toLinearMap

theorem tensor_chart_dimension (t : Fin d ↪ Fin b × Fin a)
    (Y : Fin b × Fin a → Fin d → ℂ) (ht : (Matrix.of Y).submatrix t id = 1) :
    finrank ℂ (LinearMap.ker (tensorChart t Y)) = d := by
  rw [tensorChart,LinearMap.ker_comp]
  have h := ((tensorFlat a b).symm.submoduleMap (LinearMap.ker (chartProjection t Y))).finrank_eq
  rw [Submodule.map_equiv_eq_comap_symm] at h
  exact h.symm.trans (chart_dimension t Y ht)

theorem tensor_plane_chart (S : Submodule ℂ (Fin b → Fin a → ℂ)) (hd : finrank ℂ S = d) :
    ∃ (t : Fin d ↪ Fin b × Fin a) (Y : Fin b × Fin a → Fin d → ℂ),
      (Matrix.of Y).submatrix t id = 1 ∧
      (∀ i j, Complex.normSq (Y i j) ≤ 1) ∧ LinearMap.ker (tensorChart t Y) = S := by
  obtain ⟨t,Y,ht,hb,hS⟩ := plane_chart (S.map (tensorFlat a b).toLinearMap)
    (((tensorFlat a b).submoduleMap S).finrank_eq.symm.trans hd)
  refine ⟨t,Y,ht,hb,?_⟩
  rw [tensorChart,LinearMap.ker_comp,hS]
  exact Submodule.comap_map_eq_of_injective (tensorFlat a b).injective _

/-- This is the polynomial row used for the closed rank locus. -/
def chartRow (Q : (Fin b → Fin a → ℂ) →ₗ[ℂ] (Fin b × Fin a → ℂ))
    (x : Fin N → Fin a → ℂ) (A : Matrix (Fin N) (Fin ρ) ℂ)
    (u : Fin b × Fin N) (k : Fin ρ × Fin b × Fin a) : ℂ :=
  A u.2 k.1 * Q (Pi.single u.1 (x u.2)) k.2

theorem incidence_chart_rank (Q : (Fin b → Fin a → ℂ) →ₗ[ℂ] (Fin b × Fin a → ℂ))
    (x : Fin N → Fin a → ℂ) (A : Matrix (Fin N) (Fin ρ) ℂ) :
    finrank ℂ (incidence (LinearMap.ker Q) x A) =
      finrank ℂ (Submodule.span ℂ (Set.range (chartRow Q x A))) := by
  let S := LinearMap.ker Q
  let Z := S.liftQ Q le_rfl
  have hz : Function.Injective Z :=
    LinearMap.ker_eq_bot.mp (S.ker_liftQ_eq_bot Q le_rfl le_rfl)
  let F : (Fin ρ → ((Fin b → Fin a → ℂ) ⧸ S)) →ₗ[ℂ] (Fin ρ × Fin b × Fin a → ℂ) :=
    LinearMap.pi fun k => (LinearMap.proj k.2).comp (Z.comp (LinearMap.proj k.1))
  have hi : Function.Injective F := by
    intro v w he
    funext j
    exact hz (funext fun i => congrFun he (j,i))
  have h := (Submodule.equivMapOfInjective F hi (incidence S x A)).finrank_eq
  rw [incidence,Submodule.map_span,← Set.range_comp] at h
  have he : (F ∘ (fun u : Fin b × Fin N => fun k : Fin ρ =>
      A u.2 k • S.mkQ (Pi.single u.1 (x u.2)))) = chartRow Q x A := by
    funext u k
    change Z (A u.2 k.1 • S.mkQ (Pi.single u.1 (x u.2))) k.2 = _
    rw [map_smul]
    rfl
  rw [he] at h
  exact h

#print axioms tensor_chart_dimension
#print axioms tensor_plane_chart
#print axioms incidence_chart_rank
end
end RectangularH3.FortyEight
