import ElevenConcreteGoodSet

namespace RectangularH3.ElevenCore
open scoped BigOperators Topology

def coreIncidenceMatrix (B H r : ℕ) (u : CoreState B H r) :
    Matrix (Fin H) (Fin r) ℂ :=
  u.1 * coreProductMatrix B H r u

/-- The incidence equations are exactly the vanishing of the quotient
on each actual product column. -/
theorem coreIncidenceMatrix_zero_iff (B H r : ℕ)
    (u : CoreState B H r) :
    coreIncidenceMatrix B H r u = 0 ↔
      ∀ j : Fin r, u.1.mulVec (fun k => coreProductMatrix B H r u k j) = 0 := by
  constructor
  · intro h j
    funext i
    have he := congrFun (congrFun h i) j
    simpa [coreIncidenceMatrix, Matrix.mul_apply, Matrix.mulVec,
      dotProduct] using he
  · intro h
    ext i j
    have he := congrFun (h j) i
    simpa [coreIncidenceMatrix, Matrix.mul_apply, Matrix.mulVec,
      dotProduct] using he

theorem coreIncidenceMatrix_continuous (B H r : ℕ) :
    Continuous (coreIncidenceMatrix B H r) := by
  unfold coreIncidenceMatrix
  exact continuous_fst.mul (coreProductMatrix_continuous B H r)

/-- The polynomial incidence map is strictly differentiable at every
state. The derivative is the actual Fréchet derivative, not an assumed
linear map. -/
theorem coreIncidenceMatrix_strict (B H r : ℕ) (u : CoreState B H r) :
    HasStrictFDerivAt (coreIncidenceMatrix B H r)
      (fderiv ℂ (coreIncidenceMatrix B H r) u) u := by
  have hs : ContDiff ℂ 1 (coreIncidenceMatrix B H r) := by
    unfold coreIncidenceMatrix coreProductMatrix
    fun_prop
  exact hs.contDiffAt.hasStrictFDerivAt (by norm_num)

theorem coreIncidenceMatrix_derivative_entry (B H r : ℕ)
    (u v : CoreState B H r) (i : Fin H) (j : Fin r)
    (hb : 0 < B) :
    fderiv ℂ (coreIncidenceMatrix B H r) u v i j =
      ∑ k : Fin (8*B),
        (v.1 i k * (u.2.1 j ⟨k.val / B,
          (Nat.div_lt_iff_lt_mul hb).2 (by omega)⟩ *
          u.2.2 j ⟨k.val % B,Nat.mod_lt _ hb⟩) +
        u.1 i k * (v.2.1 j ⟨k.val / B,
          (Nat.div_lt_iff_lt_mul hb).2 (by omega)⟩ *
          u.2.2 j ⟨k.val % B,Nat.mod_lt _ hb⟩ +
          u.2.1 j ⟨k.val / B,
          (Nat.div_lt_iff_lt_mul hb).2 (by omega)⟩ *
          v.2.2 j ⟨k.val % B,Nat.mod_lt _ hb⟩)) := by
  classical
  have h := (coreIncidenceMatrix_strict B H r u).hasFDerivAt
  let ev : Matrix (Fin H) (Fin r) ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)
  have he := ev.hasFDerivAt.comp u h
  have hfun : (fun z => ev (coreIncidenceMatrix B H r z)) =
      fun z => ∑ k : Fin (8*B), z.1 i k *
        (z.2.1 j ⟨k.val / B,(Nat.div_lt_iff_lt_mul hb).2 (by omega)⟩ *
         z.2.2 j ⟨k.val % B,Nat.mod_lt _ hb⟩) := by
    funext z
    simp [ev,coreIncidenceMatrix,coreProductMatrix,Matrix.mul_apply]
  rw [hfun] at he
  rw [← he.fderiv]
  simp [fderiv_sum, fderiv_mul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply] <;> ring

#print axioms coreIncidenceMatrix_derivative_entry
end RectangularH3.ElevenCore
