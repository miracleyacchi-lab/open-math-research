import CoreFanActualNonfull340
import CoreFanActualContactRank370

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module ContactMotion340 RectangularH3.Projective.MotionLift
noncomputable section

/-- Every actual row-space lift of a decomposable kernel-by-annihilator
tensor has a pair contribution in the true contact at each label.
This is the labelwise ingredient of the old tensor kernel containment. -/
theorem actual_decomposable_lift_local459 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0)
    (hRank : ∀ n : Mark293 a b c r, (literalJac293 n).rank ≤
      (literalJac293 (literalMarkOf294 (x ∘ e))).rank)
    (hSupp : ∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
      (literalJac293 n).rank = (literalJac293 (literalMarkOf294 (x ∘ e))).rank →
      (literalJac293 n) *ᵥ g = 0 → (slices293 g).rank ≤ (slices293 (fun i => eval x (f i))).rank)
    (w₀ : Fin a × Fin b → ℂ) (t₀ : Fin c → ℂ)
    (he : slices293 (fun j => eval x (f j)) *ᵥ t₀ = 0)
    (hw₀ : ∀ t : Fin c → ℂ, w₀ ⬝ᵥ (slices293 (fun j => eval x (f j)) *ᵥ t) = 0)
    (v : Arm293 a b c r → ℂ)
    (hv : (literalJac293 (literalMarkOf294 (x ∘ e))).transpose *ᵥ v =
      fun q => w₀ q.1 * t₀ q.2) (i : Fin r) :
    let p := fun k : PairArm300 a b => v (i,Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) k)
    let m := literalMarkOf294 (x ∘ e)
    let G := slices293 (fun j => eval x (f j))
    (literalPairMatrix362 m i *ᵥ p) ∈ contactImage132
      (literalBorderFirst365 m G i) (literalBorderHess365 m G i) (literalPairMatrix362 m i).mulVecLin := by
  dsimp only
  let u := x ∘ e
  let m := literalMarkOf294 u
  let g : Fiber293 a b c → ℂ := fun i => eval x (f i)
  let F : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ := fun p => C (g p)
  let M : Matrix (Fiber293 a b c) Unit ℂ := Matrix.of fun p _ => g p
  let G := slices293 g
  let p : PairArm300 a b → ℂ := Sum.elim (fun j => v (i,.inl j))
    (fun j => v (i,.inr (.inl j)))
  have hp : literalMarkPack294 m = u := by
    funext ⟨j,k⟩
    rcases k with k | (k|k) <;> rfl
  have hJ (n : Mark293 a b c r) : actualJacobian139 n.x n.y n.z = literalJac293 n := by
    apply Matrix.ext
    rintro ⟨j,s⟩ ⟨⟨k,l⟩,o⟩
    rcases s with s | (s|s) <;> simp [actualJacobian139,literalJac293]
  have hMat (n : Mark293 a b c r) (A : Matrix (Fiber293 a b c) Unit ℂ) :
      actualJacobian139 n.x n.y n.z * A = 0 ↔ literalJac293 n *ᵥ (fun p => A p ()) = 0 := by
    rw [hJ]
    constructor
    · intro h
      funext j
      exact congrFun (congrFun h j) ()
    · intro h
      ext j k
      cases k
      exact congrFun h j
  have hMove := actual_moving_pair_contact139 m.x m.y m.z M ((hMat _ _).mpr hf)
    (fun x' y' z' => by rw [hJ ⟨x',y',z'⟩,hJ m]; exact hRank ⟨x',y',z'⟩)
    (fun x' y' z' A hJ' hA => by
      rw [hJ ⟨x',y',z'⟩,hJ m] at hJ'
      exact hSupp ⟨x',y',z'⟩ (fun p => A p ()) hJ' ((hMat _ _).mp hA))
    w₀ t₀ v he hw₀ (by rw [hJ m]; exact hv)
  have hEval (w : Fin a × Fin b → ℂ) (t : Fin c → ℂ) :
      tensorEval139 M w t = (G.transpose *ᵥ w) ⬝ᵥ t := by
    classical
    rw [dotProduct_comm (G.transpose *ᵥ w) t, Matrix.dotProduct_transpose_mulVec]
    simp only [tensorEval139,dotProduct,Fintype.sum_prod_type,Matrix.col,Matrix.mulVec,
      G,slices293,M,Matrix.transpose_apply,Matrix.of_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have htest :
      (contactTests300 i F).map (eval u) = G.transpose * (pairPoly300 i).map (eval u) := by
    rw [contactTests300,Matrix.map_mul]
    congr 1
    ext j q
    simp [G,slices293,F]
  have hT (w : PairArm300 a b → ℂ) :
      (pairPoly300 (c:=c) i).map (eval u) *ᵥ w =
        pairTangent139 (m.x i) (m.y i) (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    funext q
    rw [pair_tangent_eval300]
    rfl
  have hv' : (fun k : PairArm300 a b => v (i,Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) k)) = p := by
    funext k
    cases k <;> rfl
  have hD : (contactTests300 i F).map (eval u) *ᵥ p = 0 := by
    rw [htest,← Matrix.mulVec_mulVec,hT]
    funext j
    have h := hMove.1 i (Pi.single j 1)
    rw [hEval,dotProduct_single,mul_one] at h
    exact h
  have hH (q : PairArm300 a b → ℂ)
      (hq : (contactTests300 i F).map (eval u) *ᵥ q = 0) :
      ((hessianPoly300 i F).map (eval u) *ᵥ p) ⬝ᵥ q = 0 := by
    rw [htest,← Matrix.mulVec_mulVec,hT] at hq
    have h := hMove.2 i (q ∘ Sum.inl) (q ∘ Sum.inr)
      (fun k => by rw [hEval,hq,zero_dotProduct])
    rw [actual_hessian_eval340]
    simpa only [tensorEval139,dotProduct,Matrix.col,Fintype.sum_prod_type,
      M,Matrix.transpose_apply,Matrix.of_apply,Function.comp_apply,p,Sum.elim_inl,
      Sum.elim_inr,m,literalMarkOf294,u,g] using h
  have hFirst (q : PairArm300 a b → ℂ) : literalBorderFirst365 m G i q = 0 ↔
      (contactTests300 i F).map (eval u) *ᵥ q = 0 := by
    rw [htest,← Matrix.mulVec_mulVec]
    unfold literalBorderFirst365 literalPairMatrix362
    rw [hp]
    change (dotProductEquiv ℂ (Fin c)) (_ *ᵥ (_ *ᵥ q)) = 0 ↔ _ *ᵥ (_ *ᵥ q) = 0
    rw [← (dotProductEquiv ℂ (Fin c)).map_zero]
    exact (dotProductEquiv ℂ (Fin c)).injective.eq_iff
  obtain ⟨w,hw⟩ := (border_radical132 (literalBorderFirst365 m G i) (literalBorderHess365 m G i) p).mpr
    ⟨(hFirst p).mpr hD,fun q hq => by
      change (literalHessMatrix362 m G i *ᵥ p) ⬝ᵥ q = 0
      unfold literalHessMatrix362
      rw [hp]
      exact hH q ((hFirst q).mp hq)⟩
  rw [hv']
  exact ⟨(p,w),hw,rfl⟩

#print axioms actual_decomposable_lift_local459
end
end RectangularH3.FortyEight.SmallWide
