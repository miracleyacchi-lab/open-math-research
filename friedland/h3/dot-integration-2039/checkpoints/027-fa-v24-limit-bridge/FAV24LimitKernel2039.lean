import FAV24CyclicKernel2039
import PacketLimit

open RectangularH3 Matrix Filter Topology
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P : Type*} [Fintype Q] [Fintype P]

/-- Actual source ranges in the last V24 slope parameter. The fixed
physical cancellation is maintained because only each true kernel column
is scaled, never its receiver components separately. -/
theorem grid_of_cyclicLimit2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (noFix : ∀ i, next i≠i) (l u : Q → Fin r)
    (same : ∀ q, owner (l q)=owner (u q)) (s : ℂ → Fin r → ℂ)
    (sep : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ q, l q≠u q → s t (l q)≠s t (u q))
    (v : ℂ → Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (B : Matrix (ArmIndex a b c r) P ℂ) (W : Matrix Q P ℂ)
    (cancel : baseTangentFA2039 owner next (s 0) (v 0) y z * B + div0 owner next l u y z * W = 0)
    (scale : ℂ → P → ℂ) (lead : Matrix (TensorIndex a b c) P ℂ)
    (hlead : ∀ p, Tendsto (fun t i => scale t p * (div1 owner next l u (s t) (v t) y z * W) i p)
      (𝓝[≠] (0:ℂ)) (𝓝 (fun i => lead i p)))
    (fill : Function.Surjective (((baseTangentFA2039 owner next (s 0) (v 0) y z).fromCols
        (div0 owner next l u y z)).fromCols lead).mulVec) : GridSpan a b c r := by
  classical
  let T0 := baseTangentFA2039 owner next (s 0) (v 0) y z
  let D0 := div0 owner next l u y z
  let M := T0.fromCols D0
  let D (t : ℂ) := div1 owner next l u (s t) (v t) y z * W
  let A (t : ℂ) := M.fromCols (D t)
  let S (t : ℂ) : Submodule ℂ (TensorIndex a b c → ℂ) := (A t).mulVecLin.range
  let A0 := M.fromCols lead
  have mem (j : (ArmIndex a b c r ⊕ Q) ⊕ P) :
      (fun i => A0 i j) ∈ Packet.limitRows S := by
    rcases j with j|p
    · change ∃ f : ℂ → TensorIndex a b c → ℂ,
        Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 (fun i => A0 i (.inl j))) ∧
        ∀ᶠ t in 𝓝[≠] (0:ℂ), f t ∈ S t
      refine ⟨fun _ i=>A0 i (.inl j),tendsto_const_nhds,Filter.Eventually.of_forall ?_⟩
      intro t
      refine ⟨Pi.single (.inl j) 1,?_⟩
      ext i
      simp [A,A0,Matrix.mulVec]
    · change ∃ f : ℂ → TensorIndex a b c → ℂ,
        Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 (fun i => A0 i (.inr p))) ∧
        ∀ᶠ t in 𝓝[≠] (0:ℂ), f t ∈ S t
      refine ⟨fun t i=>scale t p * D t i p,?_,Filter.Eventually.of_forall ?_⟩
      · exact hlead p
      · intro t
        refine ⟨Pi.single (.inr p) (scale t p),?_⟩
        ext i
        simp [A,Matrix.mulVec,mul_comm]
  have top : Packet.limitRows S = ⊤ := by
    apply eq_top_iff.mpr
    intro f _
    obtain ⟨u,hu⟩ := fill f
    have ex : A0.mulVec u = ∑ j,u j • (fun i => A0 i j) := by
      funext i
      simp [Matrix.mulVec,dotProduct,mul_comm]
    rw [←hu,ex]
    exact Submodule.sum_mem _ (fun j _ => (Packet.limitRows S).smul_mem (u j) (mem j))
  have ev := (Packet.eventually_top top).and sep
  obtain ⟨t,htop,hsep⟩ := ev.exists
  have eqT : baseTangentFA2039 owner next (s t) (v t) y z = T0 := by
    unfold T0 baseTangentFA2039
    congr 1
    funext j i
    simp [chartX]
  have sur : Function.Surjective (M.fromCols (D t)).mulVec := by
    intro f
    have hf : f ∈ S t := by rw [htop]; trivial
    exact hf
  apply grid_of_cyclicKernel2039 owner next noFix l u same (s t) hsep (v t) y z B W
  · rw [eqT]
    exact cancel
  · rw [eqT]
    exact sur

#print axioms grid_of_cyclicLimit2039
end
end RectangularH3.FA2039S
