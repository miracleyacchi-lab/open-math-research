import CoreFanFrozenPhysicalReadback627
import CoreFanFixedPhysicalOwnerJet626
import CoreFanPinnedDirectJet583
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

/-- An ownership test on raw cells passes to any fixed normalization of
the private columns, with the same owner and covector. -/
theorem pinned_arc_owned_zero_scratch {p s k d r E g : ℕ}
    (mark : Fin k ↪ Fin p)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (G : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
    (H : Fin k → Matrix (Fin E) (Fin g) ℂ)
    (hRaw : let T := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹
      ∀ (cell : PhysicalMixedCell387 mark s (d+1)) j,
        T.col (e.symm (higherOwnedCell574 mark cell)) ⬝ᵥ (H (higherCellOwner574 cell)).col j=0) :
    ∀ (cell : PhysicalMixedCell387 mark s (d+1)) j,
      pinnedHigherArcCells583 mark e z G cell ⬝ᵥ (H (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only at hRaw
  let T := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹
  intro cell j
  let l (i : Fin k) := dotProductEquiv ℂ (Fin E) ((H i).col j)
  have hT (cell : PhysicalMixedCell387 mark s (d+1)) :
      l (higherCellOwner574 cell) (T.col (e.symm (higherOwnedCell574 mark cell)))=0 := by
    change (H (higherCellOwner574 cell)).col j ⬝ᵥ T.col (e.symm (higherOwnedCell574 mark cell))=0
    rw [dotProduct_comm]
    exact hRaw cell j
  rw [dotProduct_comm]
  change l (higherCellOwner574 cell) (pinnedHigherArcCells583 mark e z G cell)=0
  rcases cell with i | ⟨i,q⟩
  · exact hT (.inl i)
  · change l i (∑ n, G i n q • T.col (e.symm (.inl (mark i),.inr n)))=0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun n _ => by
      rw [map_smul,show l i (T.col (e.symm (.inl (mark i),.inr n)))=0 from hT (.inr (i,n)),
        smul_zero])

#print axioms pinned_arc_owned_zero_scratch
open Filter
open scoped Topology
theorem fixed_pinned_gauge_owner_jet_scratch {a b c p s k d r E g : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (hz : HigherPinned571 mark sel z)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)).det))
    (u : ℂ → HigherGramExtra565 J c r → ℂ)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
    (dH : Fin k → Matrix (Fin E) (Fin g) ℂ)
    (hH : ∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) :
    ∀ (G₀ : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℂ),
    let Y (t : ℂ) := higherGramExtension565 e₁ e₂ (u t) (pinnedFrameAction584 A₁ A₂ z)
    let M := pinnedHigherQuotient583 e₁ e₂ e z
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N := M.comp G.symm.toLinearMap
    (∀ᶠ t in 𝓝 (0:ℂ), ∀ i j,
      (dotProductEquiv ℂ (Fin a × Fin b)).symm
        (N.dualMap (dotProductEquiv ℂ (Fin E) ((H i t).col j)))∈
          actualCoefficient460 Sum.inl word (Y t) {sel i}) →
    ∀ (cell : PhysicalMixedCell387 mark s (d+1)) j,
      pinnedHigherArcCells583 mark e z G₀ cell ⬝ᵥ (dH (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only
  intro G₀ hFlag
  exact pinned_arc_owned_zero_scratch mark e z G₀ dH
    (fixed_physical_owner_jet626 e₁ e₂ e A₁ A₂ ha hb mark sel z hz hA u word H dH hH hFlag)

#print axioms fixed_pinned_gauge_owner_jet_scratch
set_option maxHeartbeats 200000 in
theorem actual_frozen_raw_gauge_owner_jet_scratch {a b c p s k d r E g : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (hz : HigherPinned571 mark sel z)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)).det))
    (u₀ : HigherGramExtra565 J c r → ℂ)
    (m : Mark293 a b c r) (x : ℂ → Arm293 a b c r ⊕ J → ℂ)
    (hx₀ : x 0=higherGramExtension565 e₁ e₂ u₀ (pinnedFrameAction584 A₁ A₂ z))
    (hPairs : ∀ᶠ t in 𝓝 (0:ℂ),
      (∀ i j, literalMarkPack294 m (i,.inl j) = (x t ∘ Sum.inl) (i,.inl j)) ∧
      (∀ i j, literalMarkPack294 m (i,.inr (.inl j)) = (x t ∘ Sum.inl) (i,.inr (.inl j))))
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
    (dH : Fin k → Matrix (Fin E) (Fin g) ℂ)
    (hH : ∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) :
    ∀ (G₀ : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℂ),
    let M := pinnedHigherQuotient583 e₁ e₂ e z
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N := M.comp G.symm.toLinearMap
    (∀ᶠ t in 𝓝 (0:ℂ), ∀ i j,
      (dotProductEquiv ℂ (Fin a × Fin b)).symm
        (N.dualMap (dotProductEquiv ℂ (Fin E) ((H i t).col j)))∈
          actualCoefficient460 Sum.inl word (x t) {sel i}) →
    ∀ (cell : PhysicalMixedCell387 mark s (d+1)) j,
      pinnedHigherArcCells583 mark e z G₀ cell ⬝ᵥ (dH (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only
  intro G₀ hFlag
  let p := pinnedFrameAction584 A₁ A₂ z
  have hEq : ∀ᶠ t in 𝓝 (0:ℂ), x t=higherGramExtension565 e₁ e₂ (freezeHigherExtra627 (x t)) p := by
    filter_upwards [hPairs] with t ht
    apply raw_frozen_physical_readback627 e₁ e₂ p (x t)
    · intro i j
      calc
        x t (.inl (i,.inl j)) = literalMarkPack294 m (i,.inl j) := (ht.1 i j).symm
        _ = x 0 (.inl (i,.inl j)) := hPairs.self_of_nhds.1 i j
        _ = p (.inl (.inl (i,e₁ j))) := by rw [hx₀]; rfl
    · intro i j
      calc
        x t (.inl (i,.inr (.inl j))) = literalMarkPack294 m (i,.inr (.inl j)) := (ht.2 i j).symm
        _ = x 0 (.inl (i,.inr (.inl j))) := hPairs.self_of_nhds.2 i j
        _ = p (.inl (.inr (i,e₂ j))) := by rw [hx₀]; rfl
  apply fixed_pinned_gauge_owner_jet_scratch e₁ e₂ e A₁ A₂ ha hb mark sel z hz hA
    (fun t => freezeHigherExtra627 (x t)) word H dH hH G₀
  filter_upwards [hFlag,hEq] with t ht hx i j
  rw [← hx]
  exact ht i j

#print axioms actual_frozen_raw_gauge_owner_jet_scratch

set_option maxHeartbeats 240000 in
theorem actual_hVert_selected_base_from_fixed_jets_scratch {a b c p s k d r E w g D : ℕ}
    {J : Type*} {U : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z₀ : HigherPinnedAmbient571 p s k d r E → ℂ) (hz : HigherPinned571 mark sel z₀)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z₀)).det))
    (aux : HigherGramExtra565 J c r → ℂ) (m : Mark293 a b c r)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (G₀ : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
    (Z₀ : Matrix (Fin E) (Fin w) ℂ) (B₀ : Fin k → Matrix (Fin w) (Fin g) ℂ)
    (π : Matrix (Fin D) (Fin E) ℂ) :
    let x₀ := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ z₀)
    let M := pinnedHigherQuotient583 e₁ e₂ e z₀
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N := M.comp G.symm.toLinearMap
    let C := (extendedContact308 Sum.inl word x₀).dualAnnihilator
    let Dot := dotProductEquiv ℂ (Fin E)
    ∀ (Residual : U → C → Module.Dual ℂ (Fin E → ℂ) → Prop),
    (∀ u, ∃ (x : ℂ → Arm293 a b c r ⊕ J → ℂ)
      (dF : Matrix (Fin E) (Fin w) ℂ)
      (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
      (dH : Fin k → Matrix (Fin E) (Fin g) ℂ),
      x 0=x₀ ∧
      (∀ᶠ t in 𝓝 (0:ℂ),
        (∀ i j, literalMarkPack294 m (i,.inl j)=(x t ∘ Sum.inl) (i,.inl j)) ∧
        (∀ i j, literalMarkPack294 m (i,.inr (.inl j))=(x t ∘ Sum.inl) (i,.inr (.inl j)))) ∧
      (∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), ∀ i j, (dotProductEquiv ℂ (Fin a × Fin b)).symm
        (N.dualMap (Dot ((H i t).col j)))∈actualCoefficient460 Sum.inl word (x t) {sel i}) ∧
      (∀ i z, N.dualMap (Dot (Z₀.col i))=z.val → Residual u z (Dot (dF.col i))) ∧
      (∀ i, π*dH i=(π*dF)*B₀ i)) →
    ∀ u, ∃ (dF : Matrix (Fin E) (Fin w) ℂ) (dH : Fin k → Matrix (Fin E) (Fin g) ℂ),
      (∀ i z, N.dualMap (Dot (Z₀.col i))=z.val → Residual u z (Dot (dF.col i))) ∧
      (∀ i, π*dH i=(π*dF)*B₀ i) ∧
      ∀ (cell : PhysicalMixedCell387 mark s (d+1)) j,
        pinnedHigherArcCells583 mark e z₀ G₀ cell ⬝ᵥ (dH (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only
  intro Residual hJets u
  obtain ⟨x,dF,H,dH,hx,hPairs,hDH,hOwn,hResidual,hRel⟩ := hJets u
  exact ⟨dF,dH,hResidual,hRel,
    actual_frozen_raw_gauge_owner_jet_scratch e₁ e₂ e A₁ A₂ ha hb mark sel z₀ hz hA
      aux m x hx hPairs word H dH hDH G₀ hOwn⟩

#print axioms actual_hVert_selected_base_from_fixed_jets_scratch
end
end RectangularH3.FortyEight.SmallWide
