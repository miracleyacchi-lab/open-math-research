import CoreFanNestedJetsResidual620Probe
import CoreFanMovingOwnerRead618Probe
import Mathlib.Analysis.Calculus.Deriv.Polynomial
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
open scoped Topology
noncomputable section

theorem owned_covector_to_residual_section_scratch {a b c r E : ℕ} {J : Type*}
    (m : Mark293 a b c r) (x : ℂ → Arm293 a b c r ⊕ J → ℂ)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (hPairs : ∀ᶠ t in 𝓝 (0:ℂ),
      (∀ i j, literalMarkPack294 m (i,.inl j) = (x t ∘ Sum.inl) (i,.inl j)) ∧
      (∀ i j, literalMarkPack294 m (i,.inr (.inl j)) = (x t ∘ Sum.inl) (i,.inr (.inl j))))
    (o : Option (Fin r)) (v₀ : Fin E → ℂ)
    (L : ℂ → Module.Dual ℂ (Fin E → ℂ)) (dL : Module.Dual ℂ (Fin E → ℂ))
    (h0 : L 0 = dotProductEquiv ℂ (Fin E) v₀)
    (hD : ∀ y, HasDerivAt (fun t => L t y) (dL y) 0)
    (guard : Polynomial ℂ) (hg : guard.eval 0 ≠ 0)
    (hFlags : ∀ t, guard.eval t ≠ 0 →
      M.dualMap (L t) ∈ (extendedContact308 Sum.inl f (x t)).dualAnnihilator ∧
      ∀ i, o=some i → fixedPairMatrix364 m i *ᵥ
        ((dotProductEquiv ℂ (Fin a × Fin b)).symm (M.dualMap (L t)))=0) :
    let U : Finset (Fin r) := o.elim ∅ (fun i => {i})
    ∃ (l : ℂ → Fin E → ℂ) (dl : Fin E → ℂ),
      l 0=v₀ ∧ (∀ j, HasDerivAt (fun t => l t j) (dl j) 0) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), l t ∈ (actualCoefficient460 Sum.inl f (x t) U).comap (actualQuotientRead618 M)) ∧
      (∀ t, dotProductEquiv ℂ (Fin E) (l t)=L t) ∧ dotProductEquiv ℂ (Fin E) dl=dL := by
  classical
  dsimp only
  let D := dotProductEquiv ℂ (Fin E)
  let l (t : ℂ) := D.symm (L t)
  let dl := D.symm dL
  have hCoord (L' : Module.Dual ℂ (Fin E → ℂ)) (j : Fin E) :
      D.symm L' j = L' (Pi.single j 1) := by
    have he := LinearMap.congr_fun (D.apply_symm_apply L') (Pi.single j 1)
    change D.symm L' ⬝ᵥ Pi.single j 1 = _ at he
    rwa [dotProduct_single_one] at he
  refine ⟨l,dl,?_,?_,?_,fun _ => D.apply_symm_apply _,D.apply_symm_apply _⟩
  · change D.symm (L 0)=v₀
    rw [h0,LinearEquiv.symm_apply_apply]
  · intro j
    simpa only [l,dl,hCoord] using hD (Pi.single j 1)
  · filter_upwards [hPairs,(guard.hasDerivAt 0).continuousAt.eventually_ne hg] with t ht hgt
    apply (fixed_owned_physical_read_scratch m (x t) f M ht.1 ht.2 o (l t)).2
    have he : dotProductEquiv ℂ (Fin E) (l t)=L t := D.apply_symm_apply _
    rw [he]
    exact hFlags t hgt

#print axioms owned_covector_to_residual_section_scratch

set_option maxHeartbeats 240000 in
theorem actual_fixed_arc_nested_at_base_scratch {a b c r E p k g D : ℕ} {J : Type*}
    (m : Mark293 a b c r) (x : ℂ → Arm293 a b c r ⊕ J → ℂ)
    (x₀ : Arm293 a b c r ⊕ J → ℂ) (hx₀ : x 0=x₀)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (hPairs : ∀ᶠ t in 𝓝 (0:ℂ),
      (∀ i j, literalMarkPack294 m (i,.inl j) = (x t ∘ Sum.inl) (i,.inl j)) ∧
      (∀ i j, literalMarkPack294 m (i,.inr (.inl j)) = (x t ∘ Sum.inl) (i,.inr (.inl j))))
    (sel : Fin k → Fin r) (F₀ : Matrix (Fin E) (Fin p) ℂ)
    (B : Fin k → Matrix (Fin p) (Fin g) ℂ)
    (L₀ : Matrix (Fin p) (Fin E) ℂ) (π : Matrix (Fin D) (Fin E) ℂ)
    (hL : L₀*F₀=1) (hπ : π*F₀=0) :
    let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
    let K (o : Option (Fin r)) (t : ℂ) :=
      (actualCoefficient460 Sum.inl f (x t) (o.elim ∅ (fun i => {i}))).comap (actualQuotientRead618 M)
    let Dot := dotProductEquiv ℂ (Fin E)
    ∀ (R : Z → Module.Dual ℂ (Fin E → ℂ) → Prop),
    (∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ (K none t)=p ∧ ∀ i, K (some (sel i)) t≤K none t) →
    (∀ i, F₀.col i∈K none 0) →
    (∀ i j, (F₀*B i).col j∈K (some (sel i)) 0) →
    (∀ (z : Z) (l : Module.Dual ℂ (Fin E → ℂ)), M.dualMap l=z.val →
      ∀ o : Option (Fin r),
        (∀ i, o=some i → fixedPairMatrix364 m i *ᵥ
          ((dotProductEquiv ℂ (Fin a × Fin b)).symm (M.dualMap l))=0) →
        ∃ (L : ℂ → Module.Dual ℂ (Fin E → ℂ)) (dL : Module.Dual ℂ (Fin E → ℂ))
          (guard : Polynomial ℂ),
          guard.eval 0≠0 ∧ L 0=l ∧
          (∀ y, HasDerivAt (fun t => L t y) (dL y) 0) ∧
          (∀ t, guard.eval t≠0 →
            M.dualMap (L t)∈(extendedContact308 Sum.inl f (x t)).dualAnnihilator ∧
            ∀ i, o=some i → fixedPairMatrix364 m i *ᵥ
              ((dotProductEquiv ℂ (Fin a × Fin b)).symm (M.dualMap (L t)))=0) ∧
          R z dL) →
    ∃ (F : ℂ → Matrix (Fin E) (Fin p) ℂ) (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
      (dF : Matrix (Fin E) (Fin p) ℂ) (dH : Fin k → Matrix (Fin E) (Fin g) ℂ),
      F 0=F₀ ∧ (∀ i, H i 0=F₀*B i) ∧
      (∀ q i, HasDerivAt (fun t => F t q i) (dF q i) 0) ∧
      (∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), range (F t).mulVecLin=K none t ∧
        ∀ i j, (H i t).col j∈K (some (sel i)) t) ∧
      (∀ i (z : Z), M.dualMap (Dot (F₀.col i))=z.val → R z (Dot (dF.col i))) ∧
      ∀ i, π*dH i=(π*dF)*B i := by
  classical
  dsimp only
  intro R hDim hOuter hInner hArc
  let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
  let K (o : Option (Fin r)) (t : ℂ) :=
    (actualCoefficient460 Sum.inl f (x t) (o.elim ∅ (fun i => {i}))).comap (actualQuotientRead618 M)
  let Dot := dotProductEquiv ℂ (Fin E)
  have sectionFor (o : Option (Fin r)) (v₀ : Fin E → ℂ) (hv : v₀∈K o 0) :
      ∃ (l : ℂ → Fin E → ℂ) (dl : Fin E → ℂ), l 0=v₀ ∧
        (∀ j, HasDerivAt (fun t => l t j) (dl j) 0) ∧
        (∀ᶠ t in 𝓝 (0:ℂ), l t∈K o t) ∧
        ∀ (z : Z), M.dualMap (Dot v₀)=z.val → R z (Dot dl) := by
    have h0 := (fixed_owned_physical_read_scratch m (x 0) f M
      hPairs.self_of_nhds.1 hPairs.self_of_nhds.2 o v₀).mp hv
    let z₀ : Z := ⟨M.dualMap (Dot v₀), by
      change M.dualMap (Dot v₀) ∈ (extendedContact308 Sum.inl f x₀).dualAnnihilator
      rw [← hx₀]
      exact h0.1⟩
    obtain ⟨L,dL,guard,hg,hL0,hD,hFlag,hR⟩ := hArc z₀ (Dot v₀) rfl o h0.2
    obtain ⟨l,dl,hl,hD',hMem,_,hRest⟩ :=
      owned_covector_to_residual_section_scratch m x f M hPairs o v₀ L dL hL0 hD guard hg hFlag
    refine ⟨l,dl,hl,hD',hMem,?_⟩
    intro z hz
    have he : z₀=z := Subtype.ext hz
    rw [hRest,← he]
    exact hR
  refine assemble_nested_matrix_jets_with_residual_scratch (K none) (fun i => K (some (sel i)))
    F₀ B L₀ π hL hπ (by simpa only [Fintype.card_fin] using hDim)
    (fun i _ dl => ∀ z : Z, M.dualMap (Dot (F₀.col i))=z.val → R z (Dot dl))
    (fun i => sectionFor none (F₀.col i) (hOuter i)) ?_
  intro i j
  obtain ⟨l,dl,h0,hD,hMem,_⟩ := sectionFor (some (sel i)) ((F₀*B i).col j) (hInner i j)
  exact ⟨l,dl,h0,hD,hMem⟩

#print axioms actual_fixed_arc_nested_at_base_scratch
end
end RectangularH3.FortyEight.SmallWide
