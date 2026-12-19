import CoreFanActualOuterAxis492
import CoreFanMixedLiteralKernel371
import CoreFanActualContactRank370

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

theorem folded_actual_mark_local513 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ inc)) *ᵥ (fun i => eval x (f i)) = 0) :
    let m := literalMarkOf294 (x ∘ inc)
    let T := slices293 (fun p => eval x (f p))
    range T.mulVecLin ≤ actualCoefficient460 inc f x ∅ ∧
    ∀ i, T *ᵥ m.z i ∈ actualCoefficient460 inc f x {i} := by
  dsimp only
  let m := literalMarkOf294 (x ∘ inc)
  let T := slices293 (fun p => eval x (f p))
  have hF : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 := hf
  have hP := (actual_flag_support_comparison370 inc f x hf).1
  have hA (v) (hv : v∈range T.mulVecLin) :
      dotProductEquiv ℂ (Fin a × Fin b) v∈(extendedContact308 inc f x).dualAnnihilator := by
    obtain ⟨t,rfl⟩ := hv
    exact hP ⟨t,rfl⟩
  refine ⟨?_,?_⟩
  · intro v hv
    rw [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf]
    exact ⟨hA v hv,fun i => (Finset.notMem_empty _ i.property).elim⟩
  · intro i
    rw [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf]
    refine ⟨hA _ ⟨m.z i,rfl⟩,fun j => ?_⟩
    have hj : j.val=i := Finset.mem_singleton.mp j.property
    rw [hj]
    apply LinearMap.mem_ker.mpr
    have h := (mixed_literal_kernel_iff371 m T).mp hF |>.1 i
    change fixedPairMatrix364 m i *ᵥ (T *ᵥ m.z i)=0
    rwa [Matrix.mulVec_mulVec]

theorem folded_outside_image_span513 {K V W I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] W) (z : I → V) (U : Set I)
    (hz : Submodule.span K (z '' U) = ⊤) :
    Submodule.span K ((T ∘ z) '' U) = range T := by
  rw [← Submodule.map_top,← hz,Submodule.map_span,Set.image_image]
  rfl

#print axioms folded_actual_mark_local513
#print axioms folded_outside_image_span513
end
end RectangularH3.FortyEight.SmallWide
