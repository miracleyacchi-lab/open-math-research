import X2LiteralDonor0134
import X2KernelChartOrbit0134
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.X2

open scoped BigOperators

variable {K B E I₀ I₁ C : Type*} [Field K]

/-- Extend a coefficient on genuinely basic labels by zero on all other
marks of this owner. q labels and the optional special label never move
into the basic support. -/
def nativeBasicLift0203 : (B → K) →ₗ[K] ((B ⊕ E) → K) where
  toFun f := Sum.elim f (fun _ => 0)
  map_add' _ _ := by funext l; cases l <;> simp
  map_smul' _ _ := by funext l; cases l <;> simp

theorem native_basic_lift_equivariant0203 (π : Equiv.Perm B) :
    ((coordRelabel (K:=K) (ownerSitePerm0134 (E:=E) π)).toLinearMap).comp
        nativeBasicLift0203 =
      nativeBasicLift0203.comp (coordRelabel (K:=K) π).toLinearMap := by
  apply LinearMap.ext
  intro w
  funext l
  cases l <;> rfl

theorem native_coefficient_frame_span0203 {d : Type*} (π : Equiv.Perm B)
    (w : d → B → K) :
    Submodule.span K (Set.range (fun l => coordRelabel π (w l))) =
      (Submodule.span K (Set.range w)).map (coordRelabel (K:=K) π).toLinearMap := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨w l,⟨l,rfl⟩,rfl⟩
  · rintro ⟨_,⟨l,rfl⟩,rfl⟩
    exact ⟨l,rfl⟩

variable [Fintype B] [Fintype E]

/-- Original, unprojected Y on ALL labels of this owner. -/
def nativeFullY0203 (D : LiteralDonor0134 K B E I₀ C) :
    ((B ⊕ E) → K) →ₗ[K] (I₀ → K) :=
  (Matrix.of (fun row l => D.y l row)).mulVecLin

theorem native_full_Y_relabel0203 (D : LiteralDonor0134 K B E I₀ C) (π : Equiv.Perm B) :
    nativeFullY0203 (D.relabel π) =
      relabeledBasis (ownerSitePerm0134 π) (nativeFullY0203 D) := by
  apply LinearMap.ext
  intro w
  funext r
  let e := ownerSitePerm0134 (E:=E) π
  change (∑ l,(D.relabel π).y l r * w l) = ∑ l,D.y l r * w (e l)
  rw [← Equiv.sum_comp e (fun l => (D.relabel π).y l r * w l)]
  apply Finset.sum_congr rfl
  intro l _
  rw [literal_y_relabel_apply0134]

/-- The actual F_i=P_{i+1}Y_i relation over the full original owner
coordinates. If the source W_i has basic support, the relabeled frame
still gives this same exact full kernel, with the same P_{i+1}. -/
theorem native_supported_kernel_relabel0203 (D : LiteralDonor0134 K B E I₀ C)
    (Pnext : (I₀ → K) →ₗ[K] (I₁ → K))
    (W : Submodule K (B → K)) (π : Equiv.Perm B)
    (hW : LinearMap.ker (Pnext.comp (nativeFullY0203 D)) =
      W.map nativeBasicLift0203) :
    LinearMap.ker (Pnext.comp (nativeFullY0203 (D.relabel π))) =
      (W.map (coordRelabel (K:=K) π).toLinearMap).map nativeBasicLift0203 := by
  rw [native_full_Y_relabel0203,project_relabeled_frame0134,relabel_kernel0134,hW,
    ← Submodule.map_comp,native_basic_lift_equivariant0203,Submodule.map_comp]

theorem native_full_kernel_frame_relabel0203 {d : Type*} (D : LiteralDonor0134 K B E I₀ C)
    (Pnext : (I₀ → K) →ₗ[K] (I₁ → K))
    (w : d → B → K) (π : Equiv.Perm B)
    (hW : LinearMap.ker (Pnext.comp (nativeFullY0203 D)) =
      (Submodule.span K (Set.range w)).map nativeBasicLift0203) :
    LinearMap.ker (Pnext.comp (nativeFullY0203 (D.relabel π))) =
      (Submodule.span K (Set.range (fun l => coordRelabel π (w l)))).map
        nativeBasicLift0203 := by
  rw [native_coefficient_frame_span0203]
  exact native_supported_kernel_relabel0203 D Pnext _ π hW

#print axioms native_basic_lift_equivariant0203
#print axioms native_coefficient_frame_span0203
#print axioms native_full_Y_relabel0203
#print axioms native_supported_kernel_relabel0203
#print axioms native_full_kernel_frame_relabel0203

end RectangularH3.X2
