import CoreFanNativeOldContain508
import CoreFanActualLeftLocal458
import CoreFanNativeUnprojectedRank509
import CoreFanOldRankLoss510
import CoreFanActualNonfull340

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Matrix MvPolynomial

set_option maxHeartbeats 1200000 in
theorem native_nonfull_old_rank511 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0)
    (hRank : ∀ n : Mark293 a b c r, (literalJac293 n).rank ≤
      (literalJac293 (literalMarkOf294 (x ∘ e))).rank)
    (hSupp : ∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
      (literalJac293 n).rank = (literalJac293 (literalMarkOf294 (x ∘ e))).rank →
      (literalJac293 n) *ᵥ g = 0 → (slices293 g).rank ≤ (slices293 (fun i => eval x (f i))).rank)
    (hInd : LinearIndependent ℂ (literalRadial302 (x ∘ e)))
    (hR : ∀ i, rawRadialSpan313 (x ∘ e) ⊓ rawPairTangent313 (x ∘ e) i =
      Submodule.span ℂ {literalRadial302 (x ∘ e) i})
    (hp : (slices293 (fun i => eval x (f i))).rank < c) :
    let G := slices293 (fun i => eval x (f i))
    let m := literalMarkOf294 (x ∘ e)
    let S := extendedContact308 e f x
    let R := rawRadialSpan313 (x ∘ e)
    let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
    let B := actualContactPlane449 m G S R
    finrank ℂ (labelledContactTensor403 (fun i => Submodule.span ℂ {G.mulVecLin.rangeRestrict (m.z i)}) B)
      + (c-G.rank)*(E-G.rank) + r*(a+b+c) =
        (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank := by
  dsimp only
  let u := x ∘ e
  let G := slices293 (fun i => eval x (f i))
  let m := literalMarkOf294 u
  let S := extendedContact308 e f x
  let R := rawRadialSpan313 u
  let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
  let B := actualContactPlane449 m G S R
  have hPack : literalMarkPack294 m = u := by
    funext ⟨i,k⟩
    rcases k with k | (k|k) <;> rfl
  have hS (i : Fin r) : contactImageLabel449 m G i ≤ S := by
    rw [← actual_label_contact_eq490 e f x i,extendedBorder_eval308]
    unfold S extendedContact308 actualContactSum302
    exact (le_iSup (fun j : Fin r => (ker ((literalBorder300 j (fun p => C (eval x (f p)))).map
      (eval u)).mulVecLin).map ((contactImagePoly300 j).map (eval u)).mulVecLin) i).trans le_sup_left
  have hL (w) (hw : w ∈ ker (literalJac293 m).transpose.mulVecLin) (i : Fin r) :
      literalPairMatrix362 m i *ᵥ literalPairVelocity465 w i ∈ contactImageLabel449 m G i := by
    have ha := actual_left_relation_local458 e f x hf hRank hSupp w (LinearMap.mem_ker.mp hw) i
    have hV : (fun k : PairArm300 a b => w (i,Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) k)) =
      literalPairVelocity465 w i := by funext j; cases j <;> rfl
    rwa [hV] at ha
  have hRaw := native_unprojected_contact_rank509 m G S hS hL
    (by rwa [hPack]) (by
      intro i
      rw [literalPairMatrix362,hPack]
      exact hR i)
  dsimp only at hRaw
  rw [hPack] at hRaw
  have hLoss := old_rank_loss510 G m.z B (native_old_containment508 e f x hf hRank hSupp)
  have hDim := fan_actual_nonfull_width340 e f x (fan_actual_nonfull_contact340 e f x hf hRank hSupp hp)
  change G.rank + finrank ℂ (S.map R.mkQ) = E at hDim
  have hW : E-G.rank = finrank ℂ (S.map R.mkQ) := by omega
  change finrank ℂ (labelledContactTensor403 (fun i => Submodule.span ℂ {G.mulVecLin.rangeRestrict (m.z i)}) B)
      + (c-G.rank)*(E-G.rank) + r*(a+b+c) = _
  rw [hW,hLoss]
  exact hRaw

#print axioms native_nonfull_old_rank511
end RectangularH3.FortyEight.SmallWide
