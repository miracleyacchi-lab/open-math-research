import CoreFanJointFrameEventual604

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module Filter
open scoped Topology
noncomputable section

/-- Select all outer and inner section columns on a common neighbourhood;
their first jets automatically satisfy the exact nested-coordinate law. -/
theorem assemble_nested_matrix_jets620 {Q I J D K : Type}
    [Fintype Q] [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    (Z : ℂ → Submodule ℂ (Q → ℂ)) (W : K → ℂ → Submodule ℂ (Q → ℂ))
    (F₀ : Matrix Q I ℂ) (B : K → Matrix I J ℂ) (L : Matrix I Q ℂ) (π : Matrix D Q ℂ)
    (hL : L*F₀=1) (hπ : π*F₀=0)
    (hDim : ∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ (Z t)=Fintype.card I ∧ ∀ k, W k t≤Z t)
    (outer : ∀ i, ∃ (f : ℂ → Q → ℂ) (df : Q → ℂ), f 0=F₀.col i ∧
      (∀ q, HasDerivAt (fun t => f t q) (df q) 0) ∧ ∀ᶠ t in 𝓝 (0:ℂ), f t∈Z t)
    (inner : ∀ k j, ∃ (f : ℂ → Q → ℂ) (df : Q → ℂ), f 0=(F₀*B k).col j ∧
      (∀ q, HasDerivAt (fun t => f t q) (df q) 0) ∧ ∀ᶠ t in 𝓝 (0:ℂ), f t∈W k t) :
    ∃ (F : ℂ → Matrix Q I ℂ) (H : K → ℂ → Matrix Q J ℂ)
      (dF : Matrix Q I ℂ) (dH : K → Matrix Q J ℂ),
      F 0=F₀ ∧ (∀ k, H k 0=F₀*B k) ∧
      (∀ q i, HasDerivAt (fun t => F t q i) (dF q i) 0) ∧
      (∀ k q j, HasDerivAt (fun t => H k t q j) (dH k q j) 0) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), range (F t).mulVecLin=Z t ∧ ∀ k j, (H k t).col j∈W k t) ∧
      ∀ k, π*dH k=(π*dF)*B k := by
  classical
  choose f df hf₀ hfD hfM using outer
  choose h dh hh₀ hhD hhM using inner
  let F (t : ℂ) : Matrix Q I ℂ := Matrix.of fun q i => f i t q
  let H (k : K) (t : ℂ) : Matrix Q J ℂ := Matrix.of fun q j => h k j t q
  let dF : Matrix Q I ℂ := Matrix.of fun q i => df i q
  let dH (k : K) : Matrix Q J ℂ := Matrix.of fun q j => dh k j q
  have hF₀ : F 0=F₀ := Matrix.ext fun q i => congrFun (hf₀ i) q
  have hH₀ (k : K) : H k 0=F₀*B k := Matrix.ext fun q j => congrFun (hh₀ k j) q
  have hOwn : ∀ᶠ t in 𝓝 (0:ℂ), ∀ k j, (H k t).col j∈W k t :=
    Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr (hhM k)
  have hComm : ∀ᶠ t in 𝓝 (0:ℂ),
      finrank ℂ (Z t)=Fintype.card I ∧
      (∀ i, (F t).col i∈Z t) ∧ ∀ k j, (H k t).col j∈Z t := by
    filter_upwards [hDim,Filter.eventually_all.mpr hfM,hOwn] with t ⟨hD,hW⟩ hf hh
    exact ⟨hD,hf,fun k j => hW k (hh k j)⟩
  have hJoint := joint_flag_frames_eventual604 F H Z L (by rwa [hF₀]) dF
    (fun q i => hfD i q) hComm
  refine ⟨F,H,dF,dH,hF₀,hH₀,fun q i => hfD i q,fun k q j => hhD k j q,?_,?_⟩
  · filter_upwards [hJoint,hOwn] with t hj ho
    exact ⟨hj.1,ho⟩
  · intro k
    exact nested_relative_first590 F (H k) dF (dH k) L π (B k)
      (by rwa [hF₀]) (by rwa [hF₀]) (by rw [hH₀,hF₀])
      (hJoint.mono fun _ ht => ht.2 k) (fun q i => hfD i q) (fun q j => hhD k j q)

#print axioms assemble_nested_matrix_jets620
end
end RectangularH3.FortyEight.SmallWide
