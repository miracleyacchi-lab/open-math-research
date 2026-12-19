import CoreFanActualNativeOmission491
import CoreFanOldDecomposableSlice464
import CoreFanOldTensorContain463
import CoreFanMarkedContactRank456

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
open scoped TensorProduct
noncomputable section

/-- The global projection kernel is contained in the original marked
contact span in native quotient contact coordinates. -/
theorem native_old_containment508 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0)
    (hRank : ∀ n : Mark293 a b c r, (literalJac293 n).rank ≤
      (literalJac293 (literalMarkOf294 (x ∘ e))).rank)
    (hSupp : ∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
      (literalJac293 n).rank = (literalJac293 (literalMarkOf294 (x ∘ e))).rank →
      (literalJac293 n) *ᵥ g = 0 → (slices293 g).rank ≤ (slices293 (fun i => eval x (f i))).rank) :
    let G := slices293 (fun i => eval x (f i))
    let m := literalMarkOf294 (x ∘ e)
    let S := extendedContact308 e f x
    let R := rawRadialSpan313 (x ∘ e)
    let W := S.map R.mkQ
    let B := actualContactPlane449 m G S R
    ker (TensorProduct.map G.mulVecLin.rangeRestrict
      (LinearMap.id : W →ₗ[ℂ] W)) ≤ range (markedContactSum456 m.z B) := by
  classical
  dsimp only
  let u := x ∘ e
  let G := slices293 (fun i => eval x (f i))
  let m := literalMarkOf294 u
  let S := extendedContact308 e f x
  let R := rawRadialSpan313 u
  let W := S.map R.mkQ
  let B := actualContactPlane449 m G S R
  apply old_tensor_kernel_containment463 _ (LinearMap.range_eq_top.mp G.mulVecLin.range_rangeRestrict)
  intro t v
  obtain ⟨w,hw,he⟩ := v.property
  have hG : G *ᵥ t.val = 0 := by
    exact congrArg Subtype.val (LinearMap.mem_ker.mp t.property)
  have hAnn (d : Fin c → ℂ) : w ⬝ᵥ (G *ᵥ d) = 0 := by
    have hz : G.transpose *ᵥ w = 0 :=
      LinearMap.mem_ker.mp (fan_actual_contact_support322 e f x hf hw)
    rw [← Matrix.dotProduct_transpose_mulVec G, hz,dotProduct_zero]
  obtain ⟨vel,hvel,hLocal⟩ := actual_decomposable_contact_witness460 e f x hf hRank hSupp w t.val hG hAnn
  let pair (i : Fin r) := literalPairMatrix362 m i *ᵥ
    (fun k : PairArm300 a b => vel (i,Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) k))
  have hQ (i : Fin r) : R.mkQ (pair i) ∈ actualLocalQuotContact473 e f x i := by
    unfold actualLocalQuotContact473
    rw [actual_label_contact_eq490]
    exact Submodule.mem_map_of_mem (hLocal i)
  have hW (i : Fin r) : R.mkQ (pair i) ∈ W := by
    have hh := le_iSup (actualLocalQuotContact473 e f x) i (hQ i)
    rwa [actual_native_contact_sum491] at hh
  let h (i : Fin r) : B i := ⟨⟨R.mkQ (pair i),hW i⟩,Submodule.mem_map_of_mem (hLocal i)⟩
  refine ⟨h,?_⟩
  let E (j : Fin c) : ((Fin c → ℂ) ⊗[ℂ] W) →ₗ[ℂ] W :=
    TensorProduct.lift ((LinearMap.proj j).smulRight (LinearMap.id : W →ₗ[ℂ] W))
  have hE (j : Fin c) (p : Fin c → ℂ) (q : W) : E j (p ⊗ₜ[ℂ] q) = p j • q := rfl
  have hExt (z : (Fin c → ℂ) ⊗[ℂ] W) :
      (∑ j, Pi.single j (1 : ℂ) ⊗ₜ[ℂ] E j z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [hE,← TensorProduct.smul_tmul,← TensorProduct.sum_tmul]
      congr 1
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    | add p q hp hq =>
      simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,hp,hq]
  have hEq (p q : (Fin c → ℂ) ⊗[ℂ] W) (he : ∀ j, E j p = E j q) : p=q := by
    rw [← hExt p,← hExt q]
    simp only [he]
  apply hEq
  intro j
  change E j (∑ i, m.z i ⊗ₜ[ℂ] (h i : W)) = E j (t.val ⊗ₜ[ℂ] v)
  rw [map_sum,hE]
  simp only [hE]
  apply Subtype.ext
  change W.subtype (∑ i, m.z i j • (h i : W)) = W.subtype (t.val j • v)
  rw [map_sum]
  simp only [map_smul]
  change (∑ i, m.z i j • R.mkQ (pair i)) = t.val j • v.val
  rw [← he]
  exact (actual_old_decomposable_slice464 u vel w t.val hvel j).symm

#print axioms native_old_containment508
end
end RectangularH3.FortyEight.SmallWide
