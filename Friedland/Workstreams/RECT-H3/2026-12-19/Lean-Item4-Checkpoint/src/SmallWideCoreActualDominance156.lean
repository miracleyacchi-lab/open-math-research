import SmallWideCoreActualArc156

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

/-- Actual CORE_FANS chosen seed witnesses imply dominance of the marked
joint graph chart. The target polynomial is on intrinsic complementary
coordinates, and every witness is on literal rank-one factors. -/
theorem core_actual_dominance156 (D : Blocks149 n q R p)
    (hRows : ∀ i : Fin p, i.val < k →
      Function.Injective (markedMatrix156 (flatCore156 (seedCore156 D)) i).mulVec)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hSurj : Function.Surjective (coreQuotient152 D))
    (hOrd : ∀ g h (B : Fin (R g) → Fin (q h) → ℂ), OrderedCotangent149 D k g h B → B = 0) :
    ∃ L : Fin p → Matrix (Col149 n) (Out149 q) ℂ,
      (∀ i : Fin p, i.val < k →
        L i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1) ∧
      ∀ (κ : Type) [Fintype κ]
        (E : LinearMap.range (graphProject154 (n := n) (markedProject156 D L k)) ≃ₗ[ℂ] (κ → ℂ))
        (f : MvPolynomial κ ℂ), f ≠ 0 →
        ∃ z ∈ coreGraphImage156 D L k, eval (E z) f ≠ 0 := by
  classical
  let F (i : Fin p) := markedMatrix156 (flatCore156 (seedCore156 D)) i
  have hm (i : Fin p) (hi : i.val < k) : ∃ L : Matrix (Col149 n) (Out149 q) ℂ, L * F i = 1 := by
    obtain ⟨J,hJ⟩ := (F i).mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hRows i hi))
    refine ⟨LinearMap.toMatrix' J,?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,
      show Matrix.toLin' (LinearMap.toMatrix' J) = J from LinearMap.toMatrix'.symm_apply_apply J]
    exact hJ
  choose A hA using hm
  let L (i : Fin p) := if hi : i.val < k then A i hi else 0
  have hLeft (i : Fin p) (hi : i.val < k) : L i * F i = 1 := by
    simpa [L,hi] using hA i hi
  refine ⟨L,hLeft,?_⟩
  intro κ _ E f hf
  have hS : Function.Surjective (graphDifferential154 D (markedProject156 D L k)) := by
    apply graph_differential_surjective154 (k := k) D _ _ _ hRad hKer hOrd
    · intro i hi
      simp [markedProject156,not_lt.mpr hi]
    · intro i hi j
      have hM : markProjMatrix156 D L i * F i = 0 := by
        change (1 - F i * L i) * F i = 0
        rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hLeft i hi,Matrix.mul_one,sub_self]
      funext d
      have he := congrFun (congrFun hM d) j
      simpa only [markedProject156,if_pos hi,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,F,
        Matrix.mul_apply,markedMatrix156,Matrix.submatrix_apply,flatCore156,Matrix.of_apply,seedCore156,
        Matrix.zero_apply,id_eq,Pi.zero_apply] using he
  exact core_graph_dominance155 D (markedProject156 D L k) E (coreGraphImage156 D L k) hS
    (core_graph_arc156 D L hLeft hRad hKer hSurj) f hf

#print axioms core_actual_dominance156
end
end RectangularH3.FortyEight.SmallWide
