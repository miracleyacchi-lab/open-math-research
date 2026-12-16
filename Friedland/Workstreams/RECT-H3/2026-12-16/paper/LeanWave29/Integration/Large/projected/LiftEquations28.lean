import LinkedProjection28
import RelationKernel28
import MovingSection28

/-! The relation space modulo selected radials and selected lifts is
    exactly the image of the kernel of a polynomial augmented matrix.
    No basis for a quotient needs to be selected at a varying point. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {σ D : Type*} [Fintype D] {a b N p ρ : ℕ}

def augmented28
    (R : Fin N → Fin b → Fin a → MvPolynomial σ ℂ)
    (X : Fin p → Fin b → Fin a → MvPolynomial σ ℂ)
    (Q : D → Fin b → Fin a → MvPolynomial σ ℂ) :
    Matrix (Fin b × Fin a) (Fin N ⊕ Fin p ⊕ D) (MvPolynomial σ ℂ) :=
  Matrix.of fun i => Sum.elim (fun j => R j i.1 i.2)
    (Sum.elim (fun l => -X l i.1 i.2) (fun d => -Q d i.1 i.2))

theorem augmented_kernel28
    (R : Fin N → Fin b → Fin a → MvPolynomial σ ℂ)
    (X : Fin p → Fin b → Fin a → MvPolynomial σ ℂ)
    (Q : D → Fin b → Fin a → MvPolynomial σ ℂ)
    (z : σ → ℂ) (u : Fin N ⊕ Fin p ⊕ D → ℂ) :
    u ∈ LinearMap.ker ((augmented28 R X Q).map (eval z)).mulVecLin ↔
    (∑ i, u (Sum.inl i) • sectionValue28 z (R i)) -
    (∑ l, u (Sum.inr (Sum.inl l)) • sectionValue28 z (X l)) =
    ∑ d, u (Sum.inr (Sum.inr d)) • sectionValue28 z (Q d) := by
  have h (j : Fin b) (k : Fin a) :
      (((augmented28 R X Q).map (eval z)).mulVecLin u) (j,k) =
      ((∑ i, u (Sum.inl i) • sectionValue28 z (R i)) -
      (∑ l, u (Sum.inr (Sum.inl l)) • sectionValue28 z (X l)) -
      ∑ d, u (Sum.inr (Sum.inr d)) • sectionValue28 z (Q d)) j k := by
    simp [augmented28,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Finset.sum_apply,
      sectionValue28,sub_eq_add_neg,mul_comm,add_assoc]
  rw [LinearMap.mem_ker]
  conv_rhs => rw [← sub_eq_zero]
  constructor
  · intro he
    funext j k
    exact (h j k).symm.trans (congrFun he (j,k))
  · intro he
    funext i
    rcases i with ⟨j,k⟩
    rw [h,he]
    rfl

theorem augmented_relations28
    (R : Fin N → Fin b → Fin a → MvPolynomial σ ℂ)
    (X : Fin p → Fin b → Fin a → MvPolynomial σ ℂ)
    (Q : D → Fin b → Fin a → MvPolynomial σ ℂ)
    (z : σ → ℂ) :
    (LinearMap.ker ((augmented28 R X Q).map (eval z)).mulVecLin).map
      (retain28 ⟨Sum.inl,Sum.inl_injective⟩) =
    fullRelations28 (Submodule.span ℂ (Set.range (fun d => sectionValue28 z (Q d))))
      (fun l => sectionValue28 z (X l)) (fun i => sectionValue28 z (R i)) := by
  let Q₀ := Submodule.span ℂ (Set.range (fun d => sectionValue28 z (Q d)))
  let X₀ := Submodule.span ℂ (Set.range (fun l => sectionValue28 z (X l)))
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero (Q₀ ⊔ X₀)).mpr
    apply Submodule.mem_sup.mpr
    refine ⟨∑ d, u (Sum.inr (Sum.inr d)) • sectionValue28 z (Q d),?_,
      ∑ l, u (Sum.inr (Sum.inl l)) • sectionValue28 z (X l),?_,?_⟩
    · exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self d))
    · exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self l))
    · exact (sub_eq_iff_eq_add.mp ((augmented_kernel28 R X Q z u).mp hu)).symm
  · intro hv
    obtain ⟨y,hy⟩ := relation_equations28 _ _ _ v hv
    rw [← Fintype.range_linearCombination] at hy
    obtain ⟨q,hq⟩ := hy
    refine ⟨Sum.elim v (Sum.elim y q),?_,rfl⟩
    exact (augmented_kernel28 R X Q z _).mpr hq.symm

#print axioms augmented_kernel28
#print axioms augmented_relations28
end
end RectangularH3.FortyEight
