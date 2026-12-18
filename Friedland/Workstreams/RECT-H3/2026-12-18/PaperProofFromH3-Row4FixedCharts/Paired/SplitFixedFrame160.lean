import SplitFrame158
import SplitSupport153

namespace RectangularH3.SmallWide.Split160
open RectangularH3.Packet RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.SplitReverse153
open Matrix LinearMap Submodule
open scoped Matrix
noncomputable section

variable {F : Type*} [Field F] {m k d : ℕ}

/-- The coefficient source of a tail row is supported only on the
leading core coordinates, with the very same fixed donor frame. -/
def coreMask (w : ℕ) : (Fin m → F) →ₗ[F] (Fin m → F) where
  toFun x l := if l.val<w then x l else 0
  map_add' x y := by funext l; by_cases h : l.val<w <;> simp [h]
  map_smul' c x := by funext l; by_cases h : l.val<w <;> simp [h]

theorem coreMask_onLabels (w : ℕ) (x : Fin m → F) :
    coreMask w x ∈ onLabels {l : Fin m | l.val<w} := by
  intro l h
  change (if l.val<w then x l else 0)=0
  exact if_neg h

/-- To show that the mask loses no dimension on the physical kernel,
one needs only one second complementary minor with free labels in the
core. No independence of images under the receiver quotient is asserted. -/
theorem coreMask_injective_on_kernel
    (Y : Matrix (Fin m) (Fin k) F) (E₀ : Fin k ⊕ Fin d ≃ Fin m) (w : ℕ)
    (hE₀ : (Y.submatrix (inPart E₀) _root_.id).det≠0)
    (hcore : ∀ j,(outPart E₀ j).val<w) :
    Set.InjOn (coreMask w) (Yᵀ.mulVecLin.ker : Set (Fin m → F)) := by
  intro u hu v hv h
  let D := ((donorFrame E₀ Y)ᵀ).mulVecLin
  have hr : D.range=Yᵀ.mulVecLin.ker := (donorFrame_exact E₀ Y hE₀).2
  obtain ⟨x,hx⟩ : u∈D.range := hr.symm ▸ hu
  obtain ⟨y,hy⟩ : v∈D.range := hr.symm ▸ hv
  have hc : x=y := by
    funext j
    have he := congrFun h (outPart E₀ j)
    change (if (outPart E₀ j).val<w then u (outPart E₀ j) else 0) =
      (if (outPart E₀ j).val<w then v (outPart E₀ j) else 0) at he
    rw [if_pos (hcore j),if_pos (hcore j),←hx,←hy] at he
    have hv' (z : Fin d → F) :
        D z (outPart E₀ j) = (Y.submatrix (inPart E₀) _root_.id).det * z j := by
      change ((donorFrame E₀ Y)ᵀ).mulVec z (outPart E₀ j)=_
      rw [donorFrame_is_rawKernelFrame,←clearedDonor_rawKernelFrame,clearedDonor_values]
    rw [hv',hv'] at he
    exact mul_left_cancel₀ hE₀ he
  exact hx.symm.trans (hc ▸ hy)

/-- A single fixed frame provides all later columns. Taking the actual
core entries, then adjoining the distinct ordinary/earlier-pure units,
gives an injective coefficient synthesis matrix for one donor and seat. -/
theorem slot_fixed_frame_independent {J S : Type*}
    (Y : Matrix (Fin m) (Fin k) F) (E E₀ : Fin k ⊕ Fin d ≃ Fin m)
    (hE : (Y.submatrix (inPart E) _root_.id).det≠0) (hE₀ : (Y.submatrix (inPart E₀) _root_.id).det≠0)
    (w : ℕ) (hcore : ∀ j,(outPart E₀ j).val<w)
    (units : J ↪ Fin m) (hu : ∀ j,w≤(units j).val) (tail : S ↪ Fin d) :
    LinearIndependent F (Sum.elim (fun j => (Pi.single (units j) (1:F) : Fin m→F))
      (fun j => coreMask w (donorFrame E Y (tail j)))) := by
  let v : S → Fin m → F := fun j => donorFrame E Y (tail j)
  have hv : LinearIndependent F v :=
    (Matrix.mulVec_injective_iff.mp (donorFrame_exact E Y hE).1).comp tail tail.injective
  have hspan : span F (Set.range v)≤Yᵀ.mulVecLin.ker := by
    apply span_le.mpr
    rintro l ⟨j,rfl⟩
    change Yᵀ.mulVec (clearedDonor E Y (Pi.single (tail j) 1))=0
    rw [← Matrix.vecMul_transpose,Matrix.transpose_transpose,clearedDonor_killed]
  have hmask : LinearIndependent F (coreMask w ∘ v) :=
    hv.map_injOn (coreMask w) ((coreMask_injective_on_kernel Y E₀ w hE₀ hcore).mono hspan)
  exact units_and_tail_independent units {l : Fin m | l.val<w} _
    hmask (fun j => coreMask_onLabels w (v j)) (fun j => not_lt_of_ge (hu j))

#print axioms coreMask_injective_on_kernel
#print axioms slot_fixed_frame_independent
end
end RectangularH3.SmallWide.Split160

