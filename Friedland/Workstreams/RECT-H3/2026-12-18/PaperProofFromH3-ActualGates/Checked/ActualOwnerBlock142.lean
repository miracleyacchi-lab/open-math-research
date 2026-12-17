import ActualOwnerRank142

/-! Deterministic selected-plane argument. A relation forces every
    second velocity into the span of the selected second marks.
    If each induced intersection is radial the relation is trivial. -/
namespace RectangularH3.FortyEight.Mixed
open Module Matrix
noncomputable section
variable {a b p : ℕ}

theorem select_dual142 (X : Fin p → Fin a → ℂ)
    (hX : LinearIndependent ℂ X) (i : Fin p) :
    ∃ f : (Fin a → ℂ) →ₗ[ℂ] ℂ, ∀ l, f (X l) = if l = i then 1 else 0 := by
  let A : Matrix (Fin a) (Fin p) ℂ := Matrix.of fun k l => X l k
  have h : Function.Injective A.mulVecLin := Matrix.mulVec_injective_iff.mpr hX
  obtain ⟨g,hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  refine ⟨(LinearMap.proj i).comp g, ?_⟩
  intro l
  have he : g (A *ᵥ Pi.single l 1) = Pi.single l 1 := DFunLike.congr_fun hg _
  rw [Matrix.mulVec_single_one] at he
  change g (A.col l) i = _
  simp [he,Pi.single_apply,eq_comm]

theorem y_uses142 (X U : Fin p → Fin a → ℂ) (Y V : Fin p → Fin b → ℂ)
    (hX : LinearIndependent ℂ X)
    (h : ∀ j k, ∑ i, (Y i j * U i k + V i j * X i k) = 0)
    (i : Fin p) : V i ∈ Submodule.span ℂ (Set.range Y) := by
  obtain ⟨f,hf⟩ := select_dual142 X hX i
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun l => -f (U l),?_⟩
  funext j
  have hu : (∑ l, (Y l j • U l + V l j • X l)) = 0 := by
    funext k
    simpa [Finset.sum_apply] using h j k
  have he := congrArg f hu
  simp [map_sum,hf,Finset.sum_add_distrib,mul_ite] at he
  simpa [Finset.sum_apply,neg_mul,Finset.sum_neg_distrib,mul_comm] using
    (neg_eq_of_add_eq_zero_left (by rw [add_comm]; exact he) :
      -(∑ l, Y l j * f (U l)) = V i j)

theorem radial_blocks142 (X U : Fin p → Fin a → ℂ) (Y V : Fin p → Fin b → ℂ)
    (hX : LinearIndependent ℂ X) (hY : LinearIndependent ℂ Y)
    (hs : ∀ i, V i ∈ Submodule.span ℂ (Set.range Y) → V i ∈ Submodule.span ℂ {Y i})
    (h : ∀ j k, ∑ i, (Y i j * U i k + V i j * X i k) = 0) :
    ∀ i j k, Y i j * U i k + V i j * X i k = 0 := by
  choose t ht using fun i => Submodule.mem_span_singleton.mp
    (hs i (y_uses142 X U Y V hX h i))
  have he (i j) : V i j = t i * Y i j := congrFun (ht i).symm j
  intro i j k
  have hf : U i k + t i * X i k = 0 := by
    apply Fintype.linearIndependent_iff.mp hY (fun l => U l k + t l * X l k) _ i
    funext q
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Eq.trans (Finset.sum_congr rfl ?_) (h q k)
    intro l _
    rw [he]
    ring
  rw [he]
  calc
    _ = Y i j * (U i k + t i * X i k) := by ring
    _ = 0 := by rw [hf,mul_zero]

theorem line_from_others142 (Y : Fin p → Fin b → ℂ) (i : Fin p)
    (W : Submodule ℂ (Fin b → ℂ)) (hy : Y i ∈ W)
    (hi : LinearIndependent ℂ (fun j : { j : Fin p // j ≠ i } => W.mkQ (Y j.val)))
    (v : Fin b → ℂ) (hv : v ∈ W) (hm : v ∈ Submodule.span ℂ (Set.range Y)) :
    v ∈ Submodule.span ℂ {Y i} := by
  obtain ⟨q,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have he := (Submodule.Quotient.mk_eq_zero W).mpr hv
  change W.mkQ (∑ j, q j • Y j) = 0 at he
  rw [map_sum] at he
  have hi0 : W.mkQ (q i • Y i) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (W.smul_mem _ hy)
  have ht : ∑ j : { j : Fin p // j ≠ i }, (q j.val) • W.mkQ (Y j.val) = 0 := by
    rw [← Finset.sum_subtype (p := fun j => j ≠ i) (Finset.univ.erase i)
      (by simp) (fun j => q j • W.mkQ (Y j))]
    rw [Fintype.sum_subset]
    · simpa only [map_smul] using he
    · intro j hj
      simp only [Finset.mem_erase,Finset.mem_univ,and_true]
      exact fun e => hj (by subst j; rw [← map_smul]; exact hi0)
  have hz := Fintype.linearIndependent_iff.mp hi (fun j => q j.val) ht
  rw [Finset.sum_eq_single i]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro j _ hj
    rw [show q j = 0 from hz ⟨j,hj⟩,zero_smul]
  · simp

#print axioms select_dual142
#print axioms y_uses142
#print axioms radial_blocks142
#print axioms line_from_others142
end
end RectangularH3.FortyEight.Mixed
