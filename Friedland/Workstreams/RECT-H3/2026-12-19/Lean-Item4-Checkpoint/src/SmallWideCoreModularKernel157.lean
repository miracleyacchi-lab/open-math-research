import SmallWideCoreReducedMatrix151
import SplitModLift155

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open RectangularH3.SmallWide.RepChart153
noncomputable section
variable {I N D V : Type*} [Fintype I] [Fintype N] [Fintype D] [Fintype V]
  [DecidableEq I] [DecidableEq D]
variable {r : ℕ} [Fact r.Prime]

/-- Lift the actual modular co-ordinates through a pivot certificate;
the characteristic-zero lift is an exact kernel, with the SAME residue
coefficients (rather than arbitrary lifts of modular null vectors). -/
theorem lift_modular_core_frame157 (A : Matrix I N ℤ) (e : N ≃ I ⊕ D)
    (hP : (pivotLeft (A.map (Int.castRingHom (ZMod r))) e).det ≠ 0)
    (C : Matrix N V (ZMod r))
    (hC : A.map (Int.castRingHom (ZMod r)) * C = 0) :
    ∃ F : Matrix N V ℤ, A * F = 0 ∧ F.map (Int.castRingHom (ZMod r)) = C := by
  classical
  let f := Int.castRingHom (ZMod r)
  let W := rawKernelFrame A e
  have hW : (W.map f).mulVecLin.range = (A.map f).mulVecLin.ker := by
    rw [show W.map f = rawKernelFrame (A.map f) e from rawKernelFrame_map f A e]
    exact (rawKernelFrame_exact _ _ hP).2
  have hR (v : V) : C.col v ∈ (W.map f).mulVecLin.range := by
    rw [hW]
    apply LinearMap.mem_ker.mpr
    have he := congrArg (fun M : Matrix I V (ZMod r) => M.mulVec (Pi.single v 1)) hC
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,Matrix.zero_mulVec] at he
    exact he
  choose z hz using fun v => LinearMap.mem_range.mp (hR v)
  choose b hb using fun i v => ZMod.intCast_surjective (z v i)
  let T : Matrix D V ℤ := Matrix.of b
  refine ⟨W*T, ?_, ?_⟩
  · have hA : A.submatrix id e.symm = Matrix.fromCols (pivotLeft A e) (pivotRight A e) := by
      ext i j
      cases j <;> rfl
    have hW' : W.submatrix e.symm id = pivotKernel (pivotLeft A e) (pivotRight A e) := by
      ext i j
      simp [W,rawKernelFrame]
    have haz : A*W = 0 := by
      have hh := Matrix.submatrix_mul A W id e.symm id e.symm.bijective
      rw [hA,hW',pivotKernel_killed] at hh
      simpa only [Matrix.submatrix_id_id] using hh
    rw [← Matrix.mul_assoc,haz,Matrix.zero_mul]
  · rw [Matrix.map_mul]
    ext i v
    have he := congrFun (hz v) i
    change (W.map f).mulVec (z v) i = C i v at he
    rw [← he]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct,Matrix.map_apply,T,Matrix.of_apply]
    simp only [f, Int.coe_castRingHom, hb]

/-- Use existence of a finite-field inverse without materializing a
dense raw right-inverse receipt. A smaller reduced system can certify
the modular injectivity. -/
theorem int_injective_of_mod_injective157 {K : Type*} [Field K] [CharZero K] [DecidableEq V]
    (A : Matrix I V ℤ)
    (h : Function.Injective (A.map (Int.castRingHom (ZMod r))).mulVec) :
    Function.Injective (A.map (Int.castRingHom K)).mulVec := by
  classical
  let B := A.map (Int.castRingHom (ZMod r))
  obtain ⟨Q,hQ⟩ := B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let M := LinearMap.toMatrix' Q
  have hm : M * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,show Matrix.toLin' M = Q from LinearMap.toMatrix'.symm_apply_apply Q]
    exact hQ
  apply int_matrix_injective_of_mod_transpose151 (p := r) A Mᵀ
  simpa [B, Matrix.transpose_map] using congrArg Matrix.transpose hm

#print axioms lift_modular_core_frame157
#print axioms int_injective_of_mod_injective157
end
end RectangularH3.FortyEight.SmallWide
