import WideScalar69

/-!
A genuine common-mark open for owner-dependent fresh radial lists.
A moving old space is given by its actual polynomial columns, not by
an arbitrary choice of a geometric subspace independent of the marks.
-/
namespace RectangularH3.FortyEight.Wide67
open Module MvPolynomial Matrix
noncomputable section
variable {a b n d : ℕ} {I σ τ : Type}

abbrev PairPolys (a b : ℕ) (I σ : Type) := I → Fin b → Fin a → MvPolynomial σ ℂ

def oldColumns (A : PairPolys a b I σ) (z : σ → ℂ) : I → Pair31 a b :=
  fun i j k => eval z (A i j k)

def oldSpace (A : PairPolys a b I σ) (z : σ → ℂ) :=
  Submodule.span ℂ (Set.range (oldColumns A z))

def pairFlat (a b : ℕ) : Pair31 a b ≃ₗ[ℂ] (Fin b × Fin a → ℂ) where
  toFun f p := f p.1 p.2
  invFun f j k := f (j,k)
  left_inv _ := rfl
  right_inv f := by
    funext p
    cases p
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def append (A : PairPolys a b I σ) (n : ℕ) :
    Matrix (Fin b × Fin a) (I ⊕ Fin n) (MvPolynomial (σ ⊕ Marks25 n a b) ℂ) :=
  Matrix.of fun p => Sum.elim
    (fun i => rename Sum.inl (A i p.1 p.2))
    (fun i => X (.inr (i,.inr p.1)) * X (.inr (i,.inl p.2)))

private theorem span_elim (U : I → Pair31 a b) (V : Fin n → Pair31 a b) :
    Submodule.span ℂ (Set.range (Sum.elim U V)) =
      Submodule.span ℂ (Set.range U) ⊔ Submodule.span ℂ (Set.range V) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i|j,rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,rfl⟩)
  · refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨i,rfl⟩
      exact ⟨.inl i,rfl⟩
    · rintro _ ⟨j,rfl⟩
      exact ⟨.inr j,rfl⟩

variable [Fintype I]

theorem append_rank (A : PairPolys a b I σ) (z : σ ⊕ Marks25 n a b → ℂ) :
    Gale.rankC ((append A n).map (eval z)) =
      finrank ℂ (oldSpace A (z ∘ Sum.inl) ⊔
        Submodule.span ℂ (Set.range (Radial25 (z ∘ Sum.inr))) : Submodule ℂ (Pair31 a b)) := by
  let f (x : I ⊕ Fin n) : Pair31 a b :=
    x.elim (oldColumns A (z ∘ Sum.inl)) (Radial25 (z ∘ Sum.inr))
  have he : ((append A n).map (eval z)).col = (pairFlat a b) ∘ f := by
    funext i p
    rcases i with i|i
    · change eval z (rename Sum.inl (A i p.1 p.2)) =
          eval (z ∘ Sum.inl) (A i p.1 p.2)
      rw [eval_rename]
    · change eval z (X (.inr (i,.inr p.1)) * X (.inr (i,.inl p.2))) =
          z (.inr (i,.inr p.1)) * z (.inr (i,.inl p.2))
      simp only [map_mul,eval_X]
  unfold Gale.rankC
  rw [Matrix.range_mulVecLin,he]
  change finrank ℂ (Submodule.span ℂ (Set.range ((pairFlat a b).toLinearMap ∘ f))) = _
  rw [Set.range_comp,← Submodule.map_span,LinearEquiv.finrank_map_eq]
  exact congrArg (fun S : Submodule ℂ (Pair31 a b) => finrank ℂ S)
    (span_elim (oldColumns A (z ∘ Sum.inl)) (Radial25 (z ∘ Sum.inr)))

theorem projected_sum (S : Submodule ℂ (Pair31 a b)) (X : Fin n → Pair31 a b) :
    finrank ℂ (Submodule.span ℂ (Set.range (S.mkQ ∘ X))) + finrank ℂ S =
      finrank ℂ (S ⊔ Submodule.span ℂ (Set.range X) : Submodule ℂ (Pair31 a b)) := by
  let T := Submodule.span ℂ (Set.range X)
  have h := quotient_above28 (S ⊔ T) S le_sup_left
  have he : S.map S.mkQ = ⊥ := by
    apply bot_unique
    rintro _ ⟨y,hy,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  rw [Submodule.map_sup,he,bot_sup_eq] at h
  rwa [show T = Submodule.span ℂ (Set.range X) from rfl,
    Submodule.map_span,← Set.range_comp] at h


#print axioms append_rank
#print axioms projected_sum
end
end RectangularH3.FortyEight.Wide67
