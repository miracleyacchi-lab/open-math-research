import SmallWideCoreGraphSurj154

namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

def coreRowMap154 (D : Blocks149 n q R p) (i : Fin p) :
    (Col149 n → ℂ) →ₗ[ℂ] (Out149 q → ℂ) :=
  Fintype.linearCombination ℂ (D.globalF i)

/-- A graph complement is chosen only for genuinely injective marked
rows; its target is the direct product of the actual kernels of the
corresponding left inverses. -/
theorem selected_graph_core154 (D : Blocks149 n q R p)
    (hRows : ∀ i : Fin p, i.val < k → Function.Injective (coreRowMap154 D i))
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hOrd : ∀ g h (B : Fin (R g) → Fin (q h) → ℂ), OrderedCotangent149 D k g h B → B = 0) :
    ∃ L : Fin p → (Out149 q → ℂ) →ₗ[ℂ] (Col149 n → ℂ),
      (∀ i : Fin p, i.val < k → (L i).comp (coreRowMap154 D i) = LinearMap.id) ∧
      let P (i : Fin p) : (Out149 q → ℂ) →ₗ[ℂ] (Out149 q → ℂ) :=
        if i.val < k then LinearMap.id - (coreRowMap154 D i).comp (L i) else 0
      Function.Surjective (graphDifferential154 D P) := by
  classical
  choose L hL using fun i (hi : i.val < k) =>
    (coreRowMap154 D i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hRows i hi))
  let A (i : Fin p) : (Out149 q → ℂ) →ₗ[ℂ] (Col149 n → ℂ) :=
    if hi : i.val < k then L i hi else 0
  have hA (i : Fin p) (hi : i.val < k) : (A i).comp (coreRowMap154 D i) = LinearMap.id := by
    simpa [A,hi] using hL i hi
  refine ⟨A,hA,?_⟩
  apply graph_differential_surjective154 (k := k) D _ _ _ hRad hKer hOrd
  · intro i hi
    simp [not_lt.mpr hi]
  · intro i hi j
    simp only [if_pos hi, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    let z : Col149 n → ℂ := Pi.single j 1
    have hz : coreRowMap154 D i z = D.globalF i j := by
      simp [coreRowMap154,z,Fintype.linearCombination_apply_single]
    have he : A i (coreRowMap154 D i z) = z := DFunLike.congr_fun (hA i hi) z
    rw [← hz, he, sub_self]

#print axioms selected_graph_core154
end
end RectangularH3.FortyEight.SmallWide
