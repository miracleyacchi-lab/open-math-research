import CoreFanValidity239
import CoreFanLiftedFrame225
import CoreFanSeedOpen241

/-! Read selected coordinate rows on the original integer target factors.
A modular frame may choose a different quotient basis. Its selected
row ranks imply the same ranks in the canonical quotient basis. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153
noncomputable section
variable {p k n H : ℕ}

def fanSelected249 {K : Type*} (F : Matrix (Fin p × Fin n) (Fin H) K) (i : Fin p) :
    Matrix (Fin H) (Fin n) K :=
  fun d j => F (i,j) d

theorem fan_selected_transport249
    (F C : Matrix (Fin p × Fin n) (Fin H) ℂ)
    (h : F.mulVecLin.range ≤ C.mulVecLin.range) (i : Fin p)
    (hF : Function.Injective (fanSelected249 F i).mulVec) :
    Function.Injective (fanSelected249 C i).mulVec := by
  classical
  have hc (d : Fin H) : F.col d ∈ C.mulVecLin.range := by
    apply h
    refine ⟨Pi.single d 1,?_⟩
    exact Matrix.mulVec_single_one F d
  choose w hw using fun d => LinearMap.mem_range.mp (hc d)
  let U : Matrix (Fin H) (Fin H) ℂ := fun e d => w d e
  have he : C*U=F := by
    apply Matrix.ext
    intro j d
    exact congrFun (hw d) j
  have hS : Uᵀ * fanSelected249 C i = fanSelected249 F i := by
    apply Matrix.ext
    intro d j
    have hz := congrFun (congrFun he (i,j)) d
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,fanSelected249,mul_comm (U _ _)] using hz
  intro v w hq
  apply hF
  have hh := congrArg Uᵀ.mulVec hq
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hS] at hh
  exact hh

def fanIntProducts249 (X : Fin (p*n-H) → Fin p → ℤ) (Y : Fin (p*n-H) → Fin n → ℤ) :
    Matrix (Fin (p*n-H)) (Fin p × Fin n) ℤ :=
  fun l ij => X l ij.1 * Y l ij.2

theorem fan_of_modular_vertex249
    (hH : H≤p*n)
    (X : Fin (p*n-H) → Fin p → ℤ) (Y : Fin (p*n-H) → Fin n → ℤ)
    {r : ℕ} [Fact r.Prime]
    (F : Matrix (Fin p × Fin n) (Fin H) (ZMod r))
    (hp : (pivotLeft ((fanIntProducts249 X Y).map (Int.castRingHom (ZMod r)))
      (fanCanonicalPivot234 p n H hH)).det ≠ 0)
    (ha : (fanIntProducts249 X Y).map (Int.castRingHom (ZMod r)) * F = 0)
    (hSel : ∀ i : Fin p, i.val<k → Function.Injective (fanSelected249 F i).mulVec) :
    Contact.Generic (fanValid234 p k n H hH) := by
  let e := fanCanonicalPivot234 p n H hH
  let A := fanIntProducts249 X Y
  let c := Int.castRingHom ℂ
  let z := coreMarks226 (fun l i => c (X l i)) (fun l j => c (Y l j))
  let C := (coreMarkFrame226 e).map (eval z)
  have hDe : coreMarkRows226.map (eval z) = A.map c := by
    rw [show coreMarkRows226.map (eval z) = Matrix.of (fun l ij => c (X l ij.1) * c (Y l ij.2))
      from core_mark_rows_eval226 _ _]
    apply Matrix.ext
    intro l ij
    exact (map_mul c _ _).symm
  have hPivot := core_pivot_nonzero_of_mod223 A e hp
  have hCe : C = rawKernelFrame (A.map c) e := by
    exact (rawKernelFrame_map (eval z) coreMarkRows226 e).trans (congrArg (fun D => rawKernelFrame D e) hDe)
  obtain ⟨L,hAL,hL⟩ := lift_modular_core_frame157 A e hp F ha
  have hSub : (L.map c).mulVecLin.range ≤ C.mulVecLin.range := by
    rw [hCe,(rawKernelFrame_exact _ _ hPivot).2]
    rintro _ ⟨v,rfl⟩
    have hz : A.map c * L.map c = 0 := by
      rw [←Matrix.map_mul,hAL]
      ext i j
      simp
    apply LinearMap.mem_ker.mpr
    exact (Matrix.mulVec_mulVec _ _ _).trans (by rw [hz,Matrix.zero_mulVec])
  apply fan_valid_from_seed239 hH z (by rw [hDe]; exact hPivot)
  intro i hi
  have hLI : Function.Injective ((fanSelected249 L i).map c).mulVec :=
    int_injective_of_mod_injective157 _ (r := r) (by
      have hE : (fanSelected249 L i).map (Int.castRingHom (ZMod r)) = fanSelected249 F i := by
        exact congrArg (fun D => fanSelected249 D i) hL
      rw [hE]
      exact hSel i hi)
  exact fan_selected_transport249 (L.map c) C hSub i hLI

#print axioms fan_of_modular_vertex249
end
end RectangularH3.FortyEight.SmallWide
