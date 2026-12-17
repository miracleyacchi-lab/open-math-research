import ActualLeafProperSupport147

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c : ℕ}

/-- Pair-form evaluation by the literal conormal slices. -/
def actualSupportPairing148 (T : TensorIndex a b c → ℂ) :
    PairSpace a b →ₗ[ℂ] (Fin c → ℂ) where
  toFun v k := ∑ i : Fin a, ∑ j : Fin b, T (i,j,k) * v j i
  map_add' u v := by
    funext k
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' d v := by
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring

theorem actualSupportRadialZero148 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (hT : IsConormal133 z T) (i : Fin r) :
    actualSupportPairing148 T (radial (xAt z i) (yAt z i)) = 0 := by
  funext k
  have he := congrFun hT (i,.inr (.inr k))
  simpa [actualSupportPairing148,rawJac,xAt,yAt,radial,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,apply_ite,ite_mul,mul_comm] using he

def actualProjectivePairing148 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (hT : IsConormal133 z T) : (PairSpace a b ⧸ allRadials z) →ₗ[ℂ] (Fin c → ℂ) :=
  (allRadials z).liftQ (actualSupportPairing148 T) (span_le.mpr (by
    rintro v ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (actualSupportRadialZero148 z T hT i)))

theorem actualPairD_pairing148 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (i : Fin r) (v : PairIndex a b → ℂ) :
    actualSupportPairing148 T (pairLift (xAt z i) (yAt z i) (splitPair a b v)) =
      (pairD z T i).mulVec v := by
  classical
  funext k
  change ∑ p : Fin a, ∑ q : Fin b, T (p,q,k) *
    (yAt z i q * v (.inl p) + v (.inr q) * xAt z i p) = _
  have hx (p : Fin a) : pairD z T i k (.inl p) = ∑ q : Fin b, yAt z i q * T (p,q,k) := by
    simp [pairD,Fintype.sum_prod_type,ite_and,ite_mul]
  have hy (q : Fin b) : pairD z T i k (.inr q) = ∑ p : Fin a, xAt z i p * T (p,q,k) := by
    simp [pairD,Fintype.sum_prod_type,ite_and,ite_mul]
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sum_type]
  simp_rw [hx,hy,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  nth_rw 2 [Finset.sum_comm]
  congr 1
  all_goals
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
    ring

/-- Exact B_i identity against support annihilation. To replace the kernel
on the right by S, the genuine proper-support lifting identity S=P⊥ is
still required, and is not asserted in this module. -/
theorem actualProjectedB_eq148 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (hT : IsConormal133 z T) (i : Fin r) :
    (PairEvalKernel143 z T i).map (toQuot (xAt z i) (yAt z i) (allRadials z)) =
      actualPairTangent140 z i ⊓ LinearMap.ker (actualProjectivePairing148 z T hT) := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    change actualSupportPairing148 T (pairLift (xAt z i) (yAt z i) (splitPair a b u)) = 0
    rw [actualPairD_pairing148]
    exact LinearMap.mem_ker.mp hu
  · rintro ⟨⟨u,rfl⟩,h⟩
    refine ⟨u,LinearMap.mem_ker.mpr ?_,rfl⟩
    have hh := LinearMap.mem_ker.mp h
    change actualSupportPairing148 T (pairLift (xAt z i) (yAt z i) (splitPair a b u)) = 0 at hh
    rw [actualPairD_pairing148] at hh
    exact hh

theorem actualJointContact_le_support_kernel148 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (hT : IsConormal133 z T) :
    jointProjectedContact133 z T ≤ LinearMap.ker (actualProjectivePairing148 z T hT) := by
  apply iSup_le
  intro i
  have hle : radical z T i ≤ PairEvalKernel143 z T i := fun _ hu => LinearMap.mem_ker.mpr hu.1
  exact (Submodule.map_mono hle).trans (by rw [actualProjectedB_eq148 z T hT]; exact inf_le_right)

#print axioms actualProjectedB_eq148
#print axioms actualJointContact_le_support_kernel148
end
end RectangularH3.FortyEight.Mixed
