import ContactOpen
import FortyEightRowMinor

/-! A full-spark matrix can be selected *after* fixing the marks.
    The hypotheses concern intrinsic projection ranks of the entire
    relation space, not a matrix of chosen relation coefficients. -/
namespace RectangularH3.FortyEight
open Matrix Module MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {N ρ : ℕ}

def restrict28 (t : Fin ρ ↪ Fin N) : (Fin N → K) →ₗ[K] (Fin ρ → K) :=
  LinearMap.pi fun k => LinearMap.proj (t k)

theorem relation_top28 (U : Submodule K (Fin N → K))
    (hρ : ρ ≤ finrank K U)
    (hu : ∀ s t : Fin ρ ↪ Fin N,
      finrank K (U.map (restrict28 s)) = finrank K (U.map (restrict28 t))) :
    ∀ t : Fin ρ ↪ Fin N, U.map (restrict28 t) = ⊤ := by
  obtain ⟨f,hi⟩ := exists_linearIndependent_of_le_finrank hρ
  let A : Matrix (Fin N) (Fin ρ) K := Matrix.of fun i j => (f j).val i
  have hli : LinearIndependent K A.col :=
    hi.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  obtain ⟨s,hs⟩ := nonzero_row_minor A hli
  have hst : U.map (restrict28 s) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)) y
    refine Submodule.mem_map.mpr ⟨A *ᵥ x,?_,?_⟩
    · have hle : Submodule.span K (Set.range A.col) ≤ U := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact (f j).property
      apply hle
      rw [← Matrix.range_mulVecLin]
      exact ⟨x,rfl⟩
    · exact hx
  intro t
  apply Submodule.eq_top_of_finrank_eq
  rw [hu t s,hst,finrank_top]

theorem relation_spark28 [Infinite K] (U : Submodule K (Fin N → K))
    (hρ : ρ ≤ finrank K U)
    (hu : ∀ s t : Fin ρ ↪ Fin N,
      finrank K (U.map (restrict28 s)) = finrank K (U.map (restrict28 t))) :
    ∃ A : Matrix (Fin N) (Fin ρ) K, (∀ j, A.col j ∈ U) ∧
      ∀ t : Fin ρ ↪ Fin N, (A.submatrix t id).det ≠ 0 := by
  classical
  let T := Fin ρ ↪ Fin N
  have hc (t : T) (j : Fin ρ) :
      ∃ c ∈ U, restrict28 t c = (1 : Matrix (Fin ρ) (Fin ρ) K).col j := by
    apply Submodule.mem_map.mp
    rw [relation_top28 U hρ hu t]
    exact Submodule.mem_top
  choose c hc hsel using hc
  let P : Matrix (Fin N) (Fin ρ) (MvPolynomial T K) :=
    Matrix.of fun i j => ∑ t, X t * C (c t j i)
  have ev (x : T → K) (j : Fin ρ) :
      (P.map (eval x)).col j = ∑ t, x t • c t j := by
    funext i
    simp [P,Finset.sum_apply]
  have hop : Contact.Generic (fun x : T → K =>
      ∀ t : T, Function.Surjective ((P.map (eval x)).submatrix t id).mulVec) := by
    apply Contact.generic_forall
    intro t
    apply Contact.generic_surjective (P.submatrix t id)
    refine ⟨Pi.single t 1,?_⟩
    have he : ((P.submatrix t id).map (eval (Pi.single t 1))) = 1 := by
      ext i j
      change (P.map (eval (Pi.single t 1))).col j (t i) = _
      rw [ev]
      rw [show ∑ u : T, (Pi.single t (1 : K) : T → K) u • c u j = c t j from by
        rw [Finset.sum_eq_single t]
        · simp
        · intro u _ he
          simp [he]
        · simp]
      exact congrFun (hsel t j) i
    rw [he]
    exact fun y => ⟨y,Matrix.one_mulVec _⟩
  obtain ⟨x,hx⟩ := hop.nonempty
  refine ⟨P.map (eval x),?_,?_⟩
  · intro j
    rw [ev]
    exact U.sum_mem (fun t _ => U.smul_mem _ (hc t j))
  · intro t
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp (hx t)))

#print axioms relation_top28
#print axioms relation_spark28
end
end RectangularH3.FortyEight
