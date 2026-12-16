import FortyEightEvaluate
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
FORTYEIGHT §3. The lower bound concerns the span of all products from
the surviving subspaces, not merely a formal tensor-product space.
Cuts need not be independent of one another or of the original lists.
-/
namespace RectangularH3.FortyEight
open Module Finset
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n q a : ℕ}

/-- Products as functions of one *common* evaluation variable. -/
def productSpace (C : Fin n → Submodule K (Dual K V)) : Submodule K (V → K) :=
  Submodule.span K (Set.range fun v : (i : Fin n) → C i =>
    prodForm (fun i => (v i).val))

theorem productSpace_finite (C : Fin n → Submodule K (Dual K V))
    [∀ i, FiniteDimensional K (C i)] : FiniteDimensional K (productSpace C) := by
  classical
  let T (i : Fin n) := Fin (finrank K (C i))
  let b (i : Fin n) : Basis (T i) K (C i) :=
    @Module.finBasis K (C i) _ _ _ (Module.Free.of_divisionRing K (C i)) _ _
  let G (s : ∀ i, T i) := prodForm fun i => (b i (s i)).val
  have hspan : productSpace C = Submodule.span K (Set.range G) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨v,rfl⟩
      let r (i : Fin n) (j : T i) := ((b i).repr (v i)) j
      have ev (i : Fin n) (x : V) :
          (v i).val x = ∑ j : T i, r i j * (b i j).val x := by
        have he := congrArg (fun w : C i => w.val x) ((b i).sum_repr (v i))
        simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,LinearMap.sum_apply,
          LinearMap.smul_apply,smul_eq_mul] using he.symm
      apply (Submodule.mem_span_range_iff_exists_fun K).mpr
      refine ⟨fun s => ∏ i, r i (s i), ?_⟩
      funext x
      rw [sum_apply]
      change (∑ s : ∀ i, T i, (∏ i, r i (s i)) * ∏ i, (b i (s i)).val x) =
        ∏ i, (v i).val x
      simp_rw [ev]
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun _ _ => prod_mul_distrib.symm
    · apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      exact Submodule.subset_span ⟨fun i => b i (s i),rfl⟩
  rw [hspan]
  exact Module.Finite.span_of_finite K (Set.finite_range G)

/-- Exact rank cost of replacing P by its intersection with C. -/
theorem cut_codim (P C : Submodule K V) [FiniteDimensional K P] :
    finrank K (P.map C.mkQ) = finrank K P - finrank K (P ⊓ C : Submodule K V) := by
  have h := (C.mkQ.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ← P.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  omega

/-- Integer form of the positive-part bound:
B'_m ≥ (B_m - B_{m-1} ∑ h'_i)_+, m = n+1. The codimension is
computed inside each parent plane, with no condition on overlapping cuts. -/
theorem cut_product_bound [Infinite K] [FiniteDimensional K V]
    (P C : Fin (n+1) → Submodule K (Dual K V))
    (f : Fin (n+1) → Fin q → Dual K V) (hf : ∀ i j, f i j ∈ P i) (hg : Joint a f) :
    B (n+1) q a - (∑ i, (finrank K (P i) - finrank K (P i ⊓ C i : Submodule K (Dual K V))))
      * B n q a ≤ finrank K (productSpace fun i => P i ⊓ C i) := by
  classical
  choose lost u hcard hc hp hu using fun i => cut_forms (P i) (C i) (f i) (hf i)
  let D : Fin (n+1) → Submodule K (Dual K V) := fun i => P i ⊓ C i
  have : FiniteDimensional K (productSpace D) := productSpace_finite D
  let g : survivors a lost → productSpace D := fun s =>
    ⟨prodForm (fun i => u i (s.val i)),Submodule.subset_span
      ⟨fun i => ⟨u i (s.val i),hp i _,hc i _⟩,rfl⟩⟩
  have hi : LinearIndependent K g :=
    LinearIndependent.of_comp (productSpace D).subtype (corrected_li hg u lost hu)
  have hsize : (survivors a lost).card ≤ finrank K (productSpace D) := by
    simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank
  apply Nat.sub_le_iff_le_add.mpr
  apply (survivors_bound lost a).trans
  apply Nat.add_le_add hsize
  apply Nat.mul_le_mul_right
  apply sum_le_sum
  intro i _
  rw [← cut_codim]
  exact hcard i

#print axioms productSpace_finite
#print axioms cut_codim
#print axioms cut_product_bound
end
end RectangularH3.FortyEight
