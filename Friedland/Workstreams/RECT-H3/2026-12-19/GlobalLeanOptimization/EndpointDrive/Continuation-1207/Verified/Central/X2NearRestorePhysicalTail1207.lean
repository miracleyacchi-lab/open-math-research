import X2NearPhysicalRead0922
import X2NearPivot0922

namespace RectangularH3.X2
open MvPolynomial
open scoped Matrix

/-- Once the literal near owner's eta and epsilon charts are fixed,
the same physical columns allow a nonzero compensation ratio. This
does not assert that zeroing all three original raw variables at
once preserves the global H₀ determinant. -/
theorem near_restore_physical_tail1207
    {a b c r m n d : ℕ} {H I J : Type*} [Fintype H] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (g : Fin a) (P : (Fin b → ℂ) →ₗ[ℂ] (I → ℂ)) (Q : (Fin c → ℂ) →ₗ[ℂ] (J → ℂ))
    (p : H → Fin r) (basic : Fin m → H) (pn : Fin n → Fin r)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (s : H → ℂ) (dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
    (w : Fin d → Fin m → ℂ) (v : Fin d → Fin n → ℂ) :
    let L := nearNativePhysical0922 g P Q y z p basic pn s dir tilt w v
    Function.Injective (L 0).transpose.mulVec →
    ∃ ρ : ℂ, ρ ≠ 0 ∧ Function.Injective (L ρ).transpose.mulVec := by
  classical
  intro L hL
  let _ : Infinite ℂ := Infinite.of_injective (fun j : ℕ => (j : ℂ)) Nat.cast_injective
  let M : Matrix (I × J) (H ⊕ (Fin d × H)) (MvPolynomial (Fin 3) ℂ) :=
    fun i j => C (L 0 i j) + X 2 * C (L 1 i j - L 0 i j)
  have hRead (x : Fin 3 → ℂ) : M.map (eval x) = L (x 2) :=
    near_native_physical_read0922 g P Q y z p basic pn s dir tilt w v x
  obtain ⟨pick,hpick⟩ := near_minor_pivot_of_kernel0922 M (by
    rw [hRead]
    exact hL)
  have he (x : Fin 3 → ℂ) : (M.submatrix id pick).map (eval x) =
      (L (x 2)).submatrix id pick := by
    ext i j
    exact congrArg (fun A : Matrix (I × J) (H ⊕ (Fin d × H)) ℂ => A i (pick j)) (hRead x)
  obtain ⟨η,θ,ρ,hη,hθ,hρ,honto⟩ :=
    x2_ordered_physical_minor0453 (M.submatrix id pick) 1
      (fun x => (L (x 2)).submatrix id pick) (by simpa using hpick)
      (fun x _ _ => by simpa using he x)
  have hsurj : Function.Surjective ((L ρ).submatrix id pick).mulVec := by
    simpa using honto
  have hd : ((L ρ).submatrix id pick).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp hsurj))
  refine ⟨ρ,hρ,?_⟩
  intro u v huv
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  funext i
  exact congrFun huv (pick i)

#print axioms near_restore_physical_tail1207
end RectangularH3.X2
