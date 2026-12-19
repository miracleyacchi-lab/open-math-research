import CoreFanFullStationarySaturation368

namespace RectangularH3.Projective.MotionLift
open Matrix Polynomial LinearMap Module
noncomputable section

variable {K J V A R : Type*} [Field K] [Fintype J] [Fintype V]

def mixedRankOne369 (G : V → K) (l : (J → K) →ₗ[K] K) : Matrix V J K := by
  classical
  exact ((LinearMap.toSpanSingleton K (V → K) G).comp l).toMatrix'

omit [Fintype V] in
theorem mixed_rank_one_apply369 (G : V → K) (l : (J → K) →ₗ[K] K) (v : J → K) :
    mixedRankOne369 G l *ᵥ v = l v • G := by
  classical
  exact LinearMap.toMatrix'_mulVec _ _

def mixedThirdMark369 (l : (J → K) →ₗ[K] K) (w z : J → K) (t : K) : J → K :=
  z - (t * l z / (1+t*l w)) • w

omit [Fintype J] in
theorem mixed_third_inverse369 (l : (J → K) →ₗ[K] K) (w z : J → K) (t : K)
    (ht : 1+t*l w≠0) :
    mixedThirdMark369 l w z t + (t*l (mixedThirdMark369 l w z t)) • w=z := by
  let b := t*l z/(1+t*l w)
  have hb : b*(1+t*l w)=t*l z := div_mul_cancel₀ _ ht
  have he : t*l (mixedThirdMark369 l w z t)=b := by
    change t*l (z-b • w)=b
    rw [map_sub,map_smul,smul_eq_mul]
    linear_combination -hb
  rw [he]
  change z-b • w+b • w=z
  abel

/-- An explicit inverse to the common rank-one change in the third factor
solves all marked annihilation equations. These exact identities do not
require analyticity or an independently chosen family of complements. -/
theorem mixed_rank_one_pair369 (T : Matrix V J K)
    (Q : Matrix A V K) (G : V → K) (l : (J → K) →ₗ[K] K) (w : J → K)
    (hG : (Q*T) *ᵥ w=Q *ᵥ G) (t : K) (v : J → K) :
    (Q*(T+t • mixedRankOne369 G l)) *ᵥ v =
      (Q*T) *ᵥ (v+(t*l v) • w) := by
  have hQ : (Q*mixedRankOne369 G l) *ᵥ v=Q *ᵥ (mixedRankOne369 G l *ᵥ v) :=
    (Matrix.mulVec_mulVec v Q (mixedRankOne369 G l)).symm
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mulVec,Matrix.smul_mulVec,
    hQ,mixed_rank_one_apply369,Matrix.mulVec_smul,smul_smul,
    ← hG,Matrix.mulVec_add,Matrix.mulVec_smul]


/-- The perturbed tuple uses the original selected z and original selected
conormal slice. All pair-test images are the same on one regular guard. -/
theorem mixed_fixed_pair_perturbation369 [Fintype R] [Fintype A]
    (T : Matrix V J K) (Q : R → Matrix A V K) (z : R → J → K)
    (G : V → K) (l : (J → K) →ₗ[K] K) (w : R → J → K) (i : R) (u : J → K)
    (hG : ∀ j, (Q j*T) *ᵥ w j=Q j *ᵥ G)
    (hz : ∀ j, (Q j*T) *ᵥ z j=0) (hi : l (z i)=0) (hu : l u=1) :
    ∃ e : K[X], e.eval 0≠0 ∧
      let Tt := fun t => T+t • mixedRankOne369 G l
      let zt := fun t j => mixedThirdMark369 l (w j) (z j) t
      (∀ j, zt 0 j=z j) ∧
      (∀ t, zt t i=z i ∧ Tt t *ᵥ z i=T *ᵥ z i ∧ Tt t *ᵥ u=T *ᵥ u+t • G) ∧
      ∀ t, e.eval t≠0 → T.rank≤(Tt t).rank ∧
        (∀ j, 1+t*l (w j)≠0) ∧
        ∀ j, (Q j*Tt t) *ᵥ zt t j=0 ∧
          LinearMap.range (Q j*Tt t).mulVecLin=LinearMap.range (Q j*T).mulVecLin := by
  classical
  dsimp only
  let S := mixedRankOne369 G l
  let d (j : R) : K[X] := 1+X*C (l (w j))
  obtain ⟨e₀,he₀,hLo⟩ := rank_lower_on_pivot291 T S
  have hProd (t : K) : (∏ j, d j).eval t = ∏ j, (d j).eval t :=
    map_prod (Polynomial.evalRingHom t) d Finset.univ
  refine ⟨e₀*(∏ j, d j),by rw [Polynomial.eval_mul,hProd]; simp [d,he₀],?_,?_,?_⟩
  · intro j
    simp [mixedThirdMark369]
  · intro t
    refine ⟨by simp [mixedThirdMark369,hi],?_,?_⟩
    · rw [Matrix.add_mulVec,Matrix.smul_mulVec,mixed_rank_one_apply369,hi,zero_smul,smul_zero,add_zero]
    · rw [Matrix.add_mulVec,Matrix.smul_mulVec,mixed_rank_one_apply369,hu,one_smul]
  · intro t ht
    rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
    have hD (j : R) : 1+t*l (w j)≠0 := by
      have hh := ht.2
      rw [hProd] at hh
      have hp := Finset.prod_ne_zero_iff.mp hh j (Finset.mem_univ _)
      simpa only [d,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C] using hp
    refine ⟨hLo t ht.1,hD,fun j => ⟨?_,?_⟩⟩
    · rw [mixed_rank_one_pair369 T _ G l (w j) (hG j),
        mixed_third_inverse369 l _ _ _ (hD j),hz]
    · apply le_antisymm
      · rintro _ ⟨v,rfl⟩
        exact ⟨v+(t*l v) • w j,(mixed_rank_one_pair369 T _ G l (w j) (hG j) t v).symm⟩
      · rintro _ ⟨v,rfl⟩
        refine ⟨mixedThirdMark369 l (w j) v t,?_⟩
        change (Q j*(T+t • mixedRankOne369 G l)) *ᵥ _=(Q j*T) *ᵥ v
        rw [mixed_rank_one_pair369 T _ G l (w j) (hG j),
          mixed_third_inverse369 l _ _ _ (hD j)]

#print axioms mixed_fixed_pair_perturbation369
end
end RectangularH3.Projective.MotionLift
