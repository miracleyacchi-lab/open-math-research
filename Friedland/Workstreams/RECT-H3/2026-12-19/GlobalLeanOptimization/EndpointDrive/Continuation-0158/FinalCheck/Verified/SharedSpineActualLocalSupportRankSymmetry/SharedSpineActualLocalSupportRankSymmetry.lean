import SharedSpineActualSupportCurvesFromMax

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- Permuting the actual mark labels only permutes the rows of the
original three-arm normal matrix. The normal array is unchanged. -/
theorem actual_support_mark_permutation {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (π : Fin r ≃ Fin r) :
    originalNormalMatrix (x ∘ π) (y ∘ π) (z ∘ π) =
      (originalNormalMatrix x y z).submatrix (Equiv.prodCongr π (Equiv.refl _))
        (Equiv.refl _) := by
  ext ⟨s,o⟩ ⟨i,j,k⟩
  rcases o with h | h | h <;> rfl

/-- A single labelled maximum bounds all labelled literal support
restrictions on the same joint raw rank stratum, since the shared
physical zero-pivot chart and its basis do not depend on the label. -/
theorem actual_local_support_rank_bound_all_labels
    {a b c r μ p w : ℕ} {I : Type}
    (pa : Fin a) (pb : Fin b) (bU : Basis I ℂ (rawPairZeroChart pa pb)) (s : Fin r)
    (hOne : ∀ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ), (∀ i, x i pa ≠ 0) → (∀ i, y i pb ≠ 0) →
      (originalNormalMatrix x y z).rank = μ → originalNormalMatrix x y z *ᵥ N = 0 →
      finrank ℂ (LinearMap.range (rawNormal N)) = p →
      (actual_static_support_restriction N (x s) (y s) (fun j => (bU j).val)).rank ≤ w)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ) (hx : ∀ i, x i pa ≠ 0) (hy : ∀ i, y i pb ≠ 0)
    (hr : (originalNormalMatrix x y z).rank = μ) (hN : originalNormalMatrix x y z *ᵥ N = 0)
    (hp : finrank ℂ (LinearMap.range (rawNormal N)) = p) (i : Fin r) :
    (actual_static_support_restriction N (x i) (y i) (fun j => (bU j).val)).rank ≤ w := by
  classical
  let π := Equiv.swap s i
  have hπ : π s = i := Equiv.swap_apply_left _ _
  have hr' : (originalNormalMatrix (x ∘ π) (y ∘ π) (z ∘ π)).rank = μ := by
    rw [actual_support_mark_permutation, Matrix.rank_submatrix,hr]
  have hN' : originalNormalMatrix (x ∘ π) (y ∘ π) (z ∘ π) *ᵥ N = 0 := by
    funext j
    have h := congrFun hN (Equiv.prodCongr π (Equiv.refl _) j)
    rw [actual_support_mark_permutation]
    exact h
  have h := hOne (x ∘ π) (y ∘ π) (z ∘ π) N (fun i => hx (π i)) (fun i => hy (π i)) hr' hN' hp
  simpa only [Function.comp_apply,hπ] using h

/-- On the nonempty actual joint raw-rank layer with this fixed chart,
choose the rank maximum of one original label. The previous theorem
gives a common upper bound for every actual exterior label. -/
theorem actual_local_support_rank_max_exists
    {a b c r μ p : ℕ} {I : Type}
    (pa : Fin a) (pb : Fin b) (bU : Basis I ℂ (rawPairZeroChart pa pb)) (s : Fin r)
    (x₀ : Fin r → Fin a → ℂ) (y₀ : Fin r → Fin b → ℂ) (z₀ : Fin r → Fin c → ℂ)
    (N₀ : RawIndex a b c → ℂ) (hx₀ : ∀ i, x₀ i pa ≠ 0) (hy₀ : ∀ i, y₀ i pb ≠ 0)
    (hr₀ : (originalNormalMatrix x₀ y₀ z₀).rank = μ) (hN₀ : originalNormalMatrix x₀ y₀ z₀ *ᵥ N₀ = 0)
    (hp₀ : finrank ℂ (LinearMap.range (rawNormal N₀)) = p) :
    ∃ (w : ℕ) (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ),
      (∀ i, x i pa ≠ 0) ∧ (∀ i, y i pb ≠ 0) ∧
      (originalNormalMatrix x y z).rank = μ ∧ originalNormalMatrix x y z *ᵥ N = 0 ∧
      finrank ℂ (LinearMap.range (rawNormal N)) = p ∧
      (actual_static_support_restriction N (x s) (y s) (fun j => (bU j).val)).rank = w ∧
      ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
        (N' : RawIndex a b c → ℂ), (∀ i, x' i pa ≠ 0) → (∀ i, y' i pb ≠ 0) →
        (originalNormalMatrix x' y' z').rank = μ → originalNormalMatrix x' y' z' *ᵥ N' = 0 →
        finrank ℂ (LinearMap.range (rawNormal N')) = p →
        ∀ i, (actual_static_support_restriction N' (x' i) (y' i) (fun j => (bU j).val)).rank ≤ w := by
  classical
  let P (w : ℕ) : Prop :=
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ),
      (∀ i, x i pa ≠ 0) ∧ (∀ i, y i pb ≠ 0) ∧
      (originalNormalMatrix x y z).rank = μ ∧ originalNormalMatrix x y z *ᵥ N = 0 ∧
      finrank ℂ (LinearMap.range (rawNormal N)) = p ∧
      (actual_static_support_restriction N (x s) (y s) (fun j => (bU j).val)).rank = w
  let w₀ := (actual_static_support_restriction N₀ (x₀ s) (y₀ s) (fun j => (bU j).val)).rank
  have hWidth (N : RawIndex a b c → ℂ) (x : Fin a → ℂ) (y : Fin b → ℂ) :
      (actual_static_support_restriction N x y (fun j => (bU j).val)).rank ≤ c := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width
      (actual_static_support_restriction N x y (fun j => (bU j).val))
  have hSeed : P w₀ := ⟨x₀,y₀,z₀,N₀,hx₀,hy₀,hr₀,hN₀,hp₀,rfl⟩
  let w := Nat.findGreatest P c
  have hFound : P w := Nat.findGreatest_spec (P := P) (hWidth N₀ (x₀ s) (y₀ s)) hSeed
  obtain ⟨x,y,z,N,hx,hy,hr,hN,hp,hw⟩ := hFound
  refine ⟨w,x,y,z,N,hx,hy,hr,hN,hp,hw,?_⟩
  apply actual_local_support_rank_bound_all_labels pa pb bU s
  intro x' y' z' N' hx' hy' hr' hn' hp'
  exact Nat.le_findGreatest (P := P) (hWidth N' (x' s) (y' s)) ⟨x',y',z',N',hx',hy',hr',hn',hp',rfl⟩

#print axioms actual_local_support_rank_max_exists
#print axioms actual_local_support_rank_bound_all_labels
end RectangularH3.SharedSpine.Literal
