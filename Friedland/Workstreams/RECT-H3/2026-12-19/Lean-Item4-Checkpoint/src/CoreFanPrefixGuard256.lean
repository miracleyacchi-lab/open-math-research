import CoreFanPrefix255

/-! The reserve condition can be certified in the same local modular
receipt as the individual marked-plane injectivities. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153
noncomputable section
variable {p n H h : ℕ}

def fanFramePrefix256 {K : Type*} (F : Matrix (Fin p × Fin n) (Fin H) K) (e : Fin h ↪ Fin p) :
    Matrix (Fin H) (Fin h × Fin n) K :=
  fun d ij => F (e ij.1,ij.2) d

theorem fan_prefix_frame256 (F C : Matrix (Fin p × Fin n) (Fin H) ℂ)
    (e : Fin h ↪ Fin p) (hFC : F.mulVecLin.range = C.mulVecLin.range)
    (hC : Function.Injective C.mulVec)
    (hF : Function.Surjective (fanFramePrefix256 F e).mulVec) :
    Function.Surjective (fanFramePrefix256 C e).mulVec := by
  classical
  have hc (d : Fin H) : C.col d ∈ F.mulVecLin.range := by
    rw [hFC]
    refine ⟨Pi.single d 1,?_⟩
    exact Matrix.mulVec_single_one C d
  choose w hw using fun d => LinearMap.mem_range.mp (hc d)
  let U : Matrix (Fin H) (Fin H) ℂ := fun e d => w d e
  have he : F*U=C := by
    apply Matrix.ext
    intro j d
    exact congrFun (hw d) j
  have hS : Uᵀ * fanFramePrefix256 F e = fanFramePrefix256 C e := by
    apply Matrix.ext
    intro d j
    have hz := congrFun (congrFun he (e j.1,j.2)) d
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,fanFramePrefix256,mul_comm (U _ _)] using hz
  have hUi : Function.Injective U.mulVec := by
    intro u v hUV
    apply hC
    have hu := congrArg F.mulVec hUV
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he] at hu
  have hUs := (Contact.mulVec_injective_iff_transpose_surjective U).1 hUi
  intro v
  obtain ⟨a,ha⟩ := hUs v
  obtain ⟨b,hb⟩ := hF a
  refine ⟨b,?_⟩
  rw [← hS,← Matrix.mulVec_mulVec,hb,ha]

theorem fan_modular_prefix256 (hH : H≤p*n)
    (e : Fin h ↪ Fin p)
    (X : Fin (p*n-H) → Fin p → ℤ) (Y : Fin (p*n-H) → Fin n → ℤ)
    {r : ℕ} [Fact r.Prime]
    (F : Matrix (Fin p × Fin n) (Fin H) (ZMod r))
    (hp : (pivotLeft ((fanIntProducts249 X Y).map (Int.castRingHom (ZMod r)))
        (fanCanonicalPivot234 p n H hH)).det ≠ 0)
    (ha : (fanIntProducts249 X Y).map (Int.castRingHom (ZMod r)) * F = 0)
    (hI : Function.Injective F.mulVec)
    (hPrefix : Function.Surjective (fanFramePrefix256 F e).mulVec) :
    Contact.Generic (fun z : CoreMarkIndex226 (p*n-H) p n → ℂ =>
      Function.Surjective
        (fanFramePrefix256 ((coreMarkFrame226 (fanCanonicalPivot234 p n H hH)).map (eval z)) e).mulVec) := by
  let pv := fanCanonicalPivot234 p n H hH
  let D := fanIntProducts249 X Y
  let c := Int.castRingHom ℂ
  let z := coreMarks226 (fun l i => c (X l i)) (fun l j => c (Y l j))
  let C := (coreMarkFrame226 pv).map (eval z)
  have hDe : coreMarkRows226.map (eval z) = D.map c := by
    rw [show coreMarkRows226.map (eval z) =
      Matrix.of (fun l ij => c (X l ij.1) * c (Y l ij.2)) from core_mark_rows_eval226 _ _]
    apply Matrix.ext
    intro l ij
    exact (map_mul c _ _).symm
  have hPivot := core_pivot_nonzero_of_mod223 D pv hp
  have hCe : C = rawKernelFrame (D.map c) pv :=
    (rawKernelFrame_map (eval z) coreMarkRows226 pv).trans (congrArg (fun D => rawKernelFrame D pv) hDe)
  obtain ⟨L,hDL,hL⟩ := lift_modular_core_frame157 D pv hp F ha
  have hh := core_lifted_frame_exact225 D pv L hDL hp (by rwa [hL])
  have hCC : Function.Injective C.mulVec ∧ C.mulVecLin.range = (D.map c).mulVecLin.ker := by
    rw [hCe]
    exact rawKernelFrame_exact _ _ hPivot
  have hW : Function.Injective ((fanFramePrefix256 L e)ᵀ.map c).mulVec := by
    apply int_injective_of_mod_injective157 (r := r)
    have hSub : ((fanFramePrefix256 L e)ᵀ).map (Int.castRingHom (ZMod r)) =
        (fanFramePrefix256 F e)ᵀ := by
      exact congrArg (fun S => (fanFramePrefix256 S e)ᵀ) hL
    rw [hSub]
    exact (Contact.mulVec_injective_iff_transpose_surjective _).2
      (by simpa only [Matrix.transpose_transpose] using hPrefix)
  have hP : Function.Surjective (fanFramePrefix256 (L.map c) e).mulVec := by
    have hh' := (Contact.mulVec_injective_iff_transpose_surjective _).1 hW
    change Function.Surjective ((fanFramePrefix256 L e).map c).mulVec
    simpa only [Matrix.transpose_map,Matrix.transpose_transpose] using hh'
  have hs := fan_prefix_frame256 (L.map c) C e (hh.2.trans hCC.2.symm) hCC.1 hP
  exact Contact.generic_surjective (fanFramePrefix256 (coreMarkFrame226 pv) e) ⟨z,hs⟩

#print axioms fan_modular_prefix256
end
end RectangularH3.FortyEight.SmallWide
