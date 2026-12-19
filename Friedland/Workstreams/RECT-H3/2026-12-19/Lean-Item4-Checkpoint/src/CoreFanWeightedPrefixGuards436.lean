import CoreFanWeightedShortSecond426
import CoreFanPhysicalMarkFrame343
import CoreFanLowPhysical319

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
noncomputable section

theorem fan_weighted_prefix_guards436 {a b c r k : ℕ} {σ : Type*}
    (μ : Arm293 a b c r ↪ σ) (U : Finset (Fin r))
    (ha : U.card≤a) (hb : U.card≤b) (hk : U.card≤k) (hkr : k≤r)
    (d : Fin r → ℕ)
    (P : ∀ i, Matrix (Fin (d i)) (Fin b) (MvPolynomial σ ℂ))
    (hP : Generic (fun z : σ → ℂ => ∀ i
      (v : Fin (k-1) ↪ {j : Fin r // j ≠ i}),
      LinearIndependent ℂ (fun j => ((P i).map (eval z)).mulVecLin
        ((literalMarkOf294 (z ∘ μ)).y (v j).val)))) :
    Generic (fun z : σ → ℂ =>
      let m := literalMarkOf294 (z ∘ μ)
      LinearIndependent ℂ (fun i : ↥U => m.x i.val) ∧
      LinearIndependent ℂ (fun i : ↥U => m.y i.val) ∧
      (∃ p : ↥U → Fin a, ∀ i, m.x i.val (p i)≠0) ∧
      (∃ q : ↥U → Fin b, ∀ i, m.y i.val (q i)≠0) ∧
      ∀ i : ↥U, LinearIndependent ℂ (fun j : {j : ↥U // j≠i} =>
        ((P i.val).map (eval z)).mulVecLin (m.y j.val.val))) := by
  classical
  let j : ↥U ↪ Fin r := Function.Embedding.subtype (fun i => i ∈ U)
  let mU : ↥U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let t := mU.symm.toEmbedding.trans j
  apply ((physical_literal_frame_open343 μ t ha hb).and hP).mono
  intro z hz
  dsimp only
  let m := literalMarkOf294 (z ∘ μ)
  have hX : LinearIndependent ℂ (fun i : ↥U => m.x i.val) := by
    simpa [t,j,Function.comp_def,m] using hz.1.1.comp mU mU.injective
  have hY : LinearIndependent ℂ (fun i : ↥U => m.y i.val) := by
    simpa [t,j,Function.comp_def,m] using hz.1.2.comp mU mU.injective
  have hx (i : ↥U) : ∃ p, m.x i.val p≠0 := by
    by_contra h
    push Not at h
    exact hX.ne_zero i (funext h)
  have hy (i : ↥U) : ∃ q, m.y i.val q≠0 := by
    by_contra h
    push Not at h
    exact hY.ne_zero i (funext h)
  choose p hp using hx
  choose q hq using hy
  refine ⟨hX,hY,⟨p,hp⟩,⟨q,hq⟩,?_⟩
  intro i
  apply fan_weighted_short_second426 j (fun l => ((P i.val).map (eval z)).mulVecLin (m.y l)) i (k-1)
  · change k-1≤Fintype.card {j : Fin r // j ≠ i.val}
    rw [Fintype.card_subtype_compl (fun j : Fin r => j=i.val),
      Fintype.card_subtype_eq,Fintype.card_fin]
    omega
  · rw [Fintype.card_subtype_compl (fun j : ↥U => j=i),Fintype.card_subtype_eq,Fintype.card_coe]
    omega
  · exact hz.2 i.val

#print axioms fan_weighted_prefix_guards436
end
end RectangularH3.FortyEight.SmallWide
