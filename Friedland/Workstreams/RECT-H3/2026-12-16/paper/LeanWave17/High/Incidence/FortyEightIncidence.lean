import FortyEightBlockRank

/-! TORUS (1): in the column specialization, the quotient by both
the radials and the moving plane is represented by its single preimage S.
Any column forms annihilating S compute a lower bound on the incidence.
Nothing requires S to be fixed independently of the column marks. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [Fintype J] {b : ℕ}

/-- Literal generators α_i ⊗ [x_i ⊗ e_j] after quotient by S.
The first factor is recorded in its J coordinates. -/
def incidence (S : Submodule K (Fin b → V)) (x : I → V) (A : Matrix I J K) :
    Submodule K (J → ((Fin b → V) ⧸ S)) :=
  Submodule.span K (Set.range fun t : Fin b × I => fun k : J =>
    A t.2 k • S.mkQ (Pi.single t.1 (x t.2)))

omit [Fintype J] in
theorem incidence_finite (S : Submodule K (Fin b → V)) (x : I → V) (A : Matrix I J K) :
    FiniteDimensional K (incidence S x A) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

theorem eval_codes_le_incidence (S : Submodule K (Fin b → V))
    (x : I → V) (A : Matrix I J K)
    {T : Fin b → Type*} [∀ j, Fintype (T j)] (f : ∀ j, T j → Dual K V)
    (h : ∀ j l, ∀ w ∈ S, f j l (w j) = 0) :
    colRank (fun j => Submodule.span K (Set.range (fun l : T j => fun i => f j l (x i))))
      (LinearMap.range A.mulVecLin) ≤ (finrank K (incidence S x A) : ℝ) := by
  classical
  have hφ (j : Fin b) (l : T j) :
      S ≤ LinearMap.ker ((f j l).comp (LinearMap.proj j)) :=
    fun w hw => LinearMap.mem_ker.mpr (h j l w hw)
  let φ (j : Fin b) (l : T j) :=
    S.liftQ ((f j l).comp (LinearMap.proj j)) (hφ j l)
  let Y := incidence S x A
  have : FiniteDimensional K Y := incidence_finite S x A
  let U (j : Fin b) := (T j × J → K)
  let L : (J → ((Fin b → V) ⧸ S)) →ₗ[K] ∀ j, U j := LinearMap.pi fun j =>
    LinearMap.pi fun k : T j × J => (φ j k.1).comp (LinearMap.proj k.2)
  let row (j : Fin b) (i : I) : U j := fun k => f j k.1 (x i) * A i k.2
  have hrow (j : Fin b) (i : I) : Pi.single j (row j i) ∈ Y.map L := by
    apply Submodule.mem_map.mpr
    refine ⟨_,Submodule.subset_span ⟨(j,i), rfl⟩,?_⟩
    funext u
    by_cases hu : u = j
    · subst u
      rw [Pi.single_eq_same]
      funext k
      change φ j k.1 (A i k.2 • S.mkQ (Pi.single j (x i))) = _
      rw [map_smul]
      change A i k.2 * f j k.1 ((Pi.single j (x i) : Fin b → V) j) = _
      rw [Pi.single_eq_same, mul_comm]
    · rw [Pi.single_eq_of_ne hu]
      funext k
      change φ u k.1 (A i k.2 • S.mkQ (Pi.single j (x i))) = _
      rw [map_smul]
      change A i k.2 * f u k.1 ((Pi.single j (x i) : Fin b → V) u) = 0
      rw [Pi.single_eq_of_ne hu,map_zero,mul_zero]
  unfold colRank
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  apply le_trans _ (disjoint_blocks_le Y L row hrow)
  exact Finset.sum_le_sum fun j _ => (code_product_rank A (fun l : T j => fun i => f j l (x i))).le

#print axioms incidence_finite
#print axioms eval_codes_le_incidence
end
end RectangularH3.FortyEight
