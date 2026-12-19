import CoreFanMotionJointRank306

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix LinearMap Module RectangularH3.Contact
noncomputable section

/-- Restrict the common principal rank guard to a concretely specified
polynomial path through a point of that very guard. -/
theorem fan_joint_rank_on_arc307 {I J L σ : Type*}
    [Fintype I] [Fintype J] [Fintype L]
    (A : Matrix I J (MvPolynomial σ ℂ)) (B : Matrix L J (MvPolynomial σ ℂ)) :
    ∃ g : MvPolynomial σ ℂ, g ≠ 0 ∧
      ∀ v : σ → Polynomial ℂ, (eval (fun i => (v i).eval 0) g) ≠ 0 →
        ∃ e : Polynomial ℂ, e.eval 0 ≠ 0 ∧
          ∀ t : ℂ, e.eval t ≠ 0 →
            let x := fun i => (v i).eval t
            let z := fun i => (v i).eval 0
            (A.map (eval x)).rank = (A.map (eval z)).rank ∧
              finrank ℂ ((ker (A.map (eval x)).mulVecLin).map (B.map (eval x)).mulVecLin) =
              finrank ℂ ((ker (A.map (eval z)).mulVecLin).map (B.map (eval z)).mulVecLin) := by
  obtain ⟨n,m,_,_,g,hg,hgopen⟩ := fan_border_and_projected_rank_open306 A B
  refine ⟨g,hg,fun v hv => ?_⟩
  let e := MvPolynomial.eval₂ Polynomial.C v g
  have he (t : ℂ) : e.eval t = eval (fun i => (v i).eval t) g := by
    let h := (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C v)
    have heq : h = eval (fun i => (v i).eval t) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [h]
      · intro j
        simp [h]
    exact DFunLike.congr_fun heq g
  refine ⟨e,(by rw [he]; exact hv),fun t ht => ?_⟩
  have hz := hgopen _ hv
  have hx := hgopen _ (fun hz => ht ((he t).trans hz))
  exact ⟨hx.1.trans hz.1.symm,hx.2.trans hz.2.symm⟩

#print axioms fan_joint_rank_on_arc307
end
end RectangularH3.FortyEight.SmallWide
