import ActualContactBlockRank143

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c : ℕ}

def truePairEval143 (T : ConormalWord133 r a b c) (i : Fin r) :
    Matrix (Fin c) (PairIndex a b) (MvPolynomial (Marks r a b c) ℂ) :=
  (trueLocalBlock141 T i).submatrix Sum.inr Sum.inl

theorem truePairEval_eval143 (T : ConormalWord133 r a b c)
    (z : Marks r a b c → ℂ) (i : Fin r) :
    (truePairEval143 T i).map (eval z) = pairD z (eval z ∘ T) i := by
  ext k q
  exact congrFun (congrFun (trueLocalBlock_eval141 T z i) (.inr k)) (.inl q)

/-- On a common principal open all labels have the same genuine local
ranks, including the projected Hessian radical. No independent general
position assumption on the local conormal Hessians is imposed. -/
theorem actualContactUniform143 (h : Strict a b c) (hlong : L a b < c)
    (T : ConormalWord133 (expected a b c) a b c)
    (hT : ∀ z, IsConormal133 z (eval z ∘ T))
    (hsym : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) :
    ∃ m w j : ℕ, m+w+j+2 = a+b ∧ Contact.Generic (fun z =>
      ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m ∧
      (pairD z (eval z ∘ T) i).rank = w ∧
      finrank ℂ (LinearMap.range (restrictedPairHessian143 z (eval z ∘ T) i)) = j) := by
  classical
  let R := expected a b c
  have ha := h.first
  have hb := h.ordered₁
  have hr := strict_long_second_axis_room133 h hlong
  let i₀ : Fin R := ⟨0,by omega⟩
  have hrad := actual_radial_open132 (c := c) (strict_radial_room132 h)
  have htr := transverse_open132 (c := c) (⟨0,by omega⟩ : Fin a) (⟨0,by omega⟩ : Fin b)
    (strict_screen_room132 h)
  have ho := (((Contact.generic_forall (fun i => max_rank28 (trueLocalBlock141 T i))).and
    (Contact.generic_forall (fun i => max_rank28 (truePairEval143 T i)))).and hrad).and htr
  obtain ⟨x,⟨⟨⟨hxb,hxd⟩,hxr⟩,hxt⟩⟩ := ho.nonempty
  let m := finrank ℂ (ProjectedContact133 x (eval x ∘ T) i₀)
  let w := (pairD x (eval x ∘ T) i₀).rank
  let j := finrank ℂ (LinearMap.range (restrictedPairHessian143 x (eval x ∘ T) i₀))
  have hx := coordinates_nonzero_of_radial132 x hxr i₀
  have hs : m+w+j+2 = a+b := actualProjectedHessianRank143 x (eval x ∘ T)
    i₀ (hT x) hx.1 hx.2 (hxt i₀)
  refine ⟨m,w,j,hs,ho.mono ?_⟩
  rintro z ⟨⟨⟨hbz,hdz⟩,hzr⟩,hzt⟩ i
  let g := Equiv.swap i₀ i
  have hg : g i₀ = i := Equiv.swap_apply_left _ _
  have hgb (u : Marks R a b c → ℂ) :
      (trueLocalBlock141 T i₀).map (eval (u ∘ markAction a b c g)) =
      (trueLocalBlock141 T i).map (eval u) := by
    rw [trueLocalBlock_equivariant141 T hsym,hg]
  have hgd (u : Marks R a b c → ℂ) :
      (truePairEval143 T i₀).map (eval (u ∘ markAction a b c g)) =
      (truePairEval143 T i).map (eval u) := by
    ext k q
    exact congrFun (congrFun (hgb u) (.inr k)) (.inl q)
  have hB : (block z (eval z ∘ T) i).rank = (block x (eval x ∘ T) i₀).rank := by
    rw [← trueLocalBlock_eval141,← trueLocalBlock_eval141]
    apply le_antisymm
    · have hh := hxb i₀ (z ∘ markAction a b c g)
      rw [hgb] at hh
      exact hh
    · have hh := hbz i (x ∘ markAction a b c g)
      rw [trueLocalBlock_equivariant141 T hsym,show g i = i₀ from Equiv.swap_apply_right _ _] at hh
      exact hh
  have hD : (pairD z (eval z ∘ T) i).rank = w := by
    change _ = (pairD x (eval x ∘ T) i₀).rank
    rw [← truePairEval_eval143,← truePairEval_eval143]
    apply le_antisymm
    · have hh := hxd i₀ (z ∘ markAction a b c g)
      rw [hgd] at hh
      exact hh
    · have he : (truePairEval143 T i).map (eval (x ∘ markAction a b c g)) =
          (truePairEval143 T i₀).map (eval x) := by
        ext k q
        have hh := trueLocalBlock_equivariant141 T hsym x g i
        rw [show g i = i₀ from Equiv.swap_apply_right _ _] at hh
        exact congrFun (congrFun hh (.inr k)) (.inl q)
      have hh := hdz i (x ∘ markAction a b c g)
      rw [he] at hh
      exact hh
  have hz := coordinates_nonzero_of_radial132 z hzr i
  have bz := actualProjectedBlockRank143 z (eval z ∘ T) i (hT z) hz.1 hz.2 (hzt i)
  have bx := actualProjectedBlockRank143 x (eval x ∘ T) i₀ (hT x) hx.1 hx.2 (hxt i₀)
  change m + _ + 2 = a+b+w at bx
  have hm : finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m := by omega
  have hz' := actualProjectedHessianRank143 z (eval z ∘ T) i (hT z) hz.1 hz.2 (hzt i)
  refine ⟨hm,hD,?_⟩
  omega

#print axioms actualContactUniform143
end
end RectangularH3.FortyEight.Mixed
