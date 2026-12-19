import CoreFanLiteralContactSum302
import CoreFanMotionZReadout300

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix LinearMap Module RectangularH3.Contact
noncomputable section

private def verticalMotion306 {I J L A : Type*} (F : Matrix I J A) (X : Matrix L J A) :
    Matrix (I ⊕ L) J A :=
  Matrix.of fun i j => Sum.elim (fun i => F i j) (fun i => X i j) i

private theorem vertical_kernel_rank306 {I J L : Type*}
    [Fintype I] [Fintype J] [Fintype L]
    (F : Matrix I J ℂ) (X : Matrix L J ℂ) :
    finrank ℂ ((ker F.mulVecLin).map X.mulVecLin) + F.rank =
      (verticalMotion306 F X).rank := by
  let T := verticalMotion306 F X
  have hk : ker T.mulVecLin = ker (F.mulVecLin.prod X.mulVecLin) := by
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      apply Prod.ext
      · funext i
        exact congrFun h (Sum.inl i)
      · funext i
        exact congrFun h (Sum.inr i)
    · intro h
      funext i
      cases i with
      | inl j => exact congrFun (congrArg Prod.fst h) j
      | inr j => exact congrFun (congrArg Prod.snd h) j
  have hT := T.mulVecLin.finrank_range_add_finrank_ker
  have hP := (F.mulVecLin.prod X.mulVecLin).finrank_range_add_finrank_ker
  have hm := RectangularH3.Projective.rank_projected_kernel F.mulVecLin X.mulVecLin
  change _ + F.rank = _ at hm
  change T.rank + _ = _ at hT
  rw [hk] at hT
  change _ = T.rank
  omega

theorem fan_global_rank_open306 {I J σ : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial σ ℂ)) :
    ∃ n : ℕ, (∀ x : σ → ℂ, (A.map (eval x)).rank ≤ n) ∧
      Generic (fun x : σ → ℂ => (A.map (eval x)).rank = n) := by
  classical
  let P (n : ℕ) := ∃ x : σ → ℂ, (A.map (eval x)).rank=n
  let x₀ : σ → ℂ := 0
  let n := Nat.findGreatest P (Fintype.card J)
  obtain ⟨z,hz⟩ : P n := Nat.findGreatest_spec
    (Matrix.rank_le_card_width (A.map (eval x₀))) ⟨x₀,rfl⟩
  have hmax (x : σ → ℂ) : (A.map (eval x)).rank ≤ n :=
    Nat.le_findGreatest (Matrix.rank_le_card_width (A.map (eval x))) ⟨x,rfl⟩
  refine ⟨n,hmax,(fan_generic_poly_rank294 A z).mono (fun x hx => ?_)⟩
  rw [hz] at hx
  exact (hmax x).antisymm hx

/-- On a single principal open, the true border rank is global maximal,
and its projected-kernel dimension is maximal among borders of this rank. -/
theorem fan_border_and_projected_rank_open306 {I J L σ : Type*}
    [Fintype I] [Fintype J] [Fintype L]
    (A : Matrix I J (MvPolynomial σ ℂ)) (B : Matrix L J (MvPolynomial σ ℂ)) :
    ∃ n m : ℕ,
      (∀ x : σ → ℂ, (A.map (eval x)).rank ≤ n) ∧
      (∀ x : σ → ℂ, (A.map (eval x)).rank = n →
        finrank ℂ ((ker (A.map (eval x)).mulVecLin).map (B.map (eval x)).mulVecLin) ≤ m) ∧
      Generic (fun x : σ → ℂ => (A.map (eval x)).rank=n ∧
        finrank ℂ ((ker (A.map (eval x)).mulVecLin).map (B.map (eval x)).mulVecLin)=m) := by
  obtain ⟨n,hAn,gA⟩ := fan_global_rank_open306 A
  obtain ⟨q,hQn,gQ⟩ := fan_global_rank_open306 (verticalMotion306 A B)
  have hmap (x : σ → ℂ) :
      (verticalMotion306 A B).map (eval x) =
        verticalMotion306 (A.map (eval x)) (B.map (eval x)) := by
    apply Matrix.ext
    rintro (i|l) j <;> rfl
  refine ⟨n,q-n,hAn,fun x hx => ?_,(gA.and gQ).mono (fun x ⟨ha,hq⟩ => ⟨ha,?_⟩)⟩
  · have h := hQn x
    rw [hmap,← vertical_kernel_rank306,hx] at h
    omega
  · rw [hmap,← vertical_kernel_rank306,ha] at hq
    omega

#print axioms fan_border_and_projected_rank_open306
end
end RectangularH3.FortyEight.SmallWide
