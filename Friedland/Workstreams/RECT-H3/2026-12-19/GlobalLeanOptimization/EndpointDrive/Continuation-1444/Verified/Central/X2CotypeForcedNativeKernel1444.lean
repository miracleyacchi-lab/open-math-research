import X2OwnerCofactorAction1328
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.X2
open Matrix
open LinearMap Submodule Module

variable {K F N A : Type*} [Field K]
  [Fintype F] [DecidableEq F]

/-- Forced kernel in a cofactor chart: prescribed source columns map
into the native Next plane by actual multiplication. The dimension of the
actual intersection then precludes any unrecorded kernel directions. -/
theorem x2_cotype_forced_native_kernel1444
    (S : Matrix F F K) (T : Matrix N F K) (Next : Submodule K (N → K))
    (i : A → F) (hTarget : ∀ a,T.col (i a) ∈ Next)
    (hD : finrank K (Submodule.span K (Set.range fun a => S.col (i a))) =
      finrank K ((LinearMap.range (T*S.adjugate).mulVecLin) ⊓ Next : Submodule K (N → K)))
    (hJ : Function.Injective (T*S.adjugate).mulVec) :
    (Next.mkQ.comp (T*S.adjugate).mulVecLin).ker =
      Submodule.span K (Set.range fun a => S.col (i a)) := by
  let J := T*S.adjugate
  let W := Submodule.span K (Set.range fun a => S.col (i a))
  let L := (Next.mkQ.comp J.mulVecLin).ker
  have eq₀ : J*S = S.det • T := by
    unfold J
    rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  have heq (a : A) : J.mulVec (S.col (i a)) = S.det • T.col (i a) :=
    congrArg (fun M : Matrix N F K => M.col (i a)) eq₀
  have hw : W ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change Next.mkQ (J.mulVec (S.col (i a))) = 0
    rw [heq]
    exact (Submodule.Quotient.mk_eq_zero Next).mpr (Next.smul_mem _ (hTarget a))
  have hImg : L.map J.mulVecLin = (LinearMap.range J.mulVecLin) ⊓ Next := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,rfl⟩,(Submodule.Quotient.mk_eq_zero Next).mp hy⟩
    · rintro ⟨⟨y,rfl⟩,hy⟩
      exact ⟨y,(Submodule.Quotient.mk_eq_zero Next).mpr hy,rfl⟩
  have hMap := (Submodule.equivMapOfInjective J.mulVecLin hJ L).finrank_eq
  have hFin : finrank K W = finrank K L := by
    rw [hMap,hImg]
    exact hD
  exact (Submodule.eq_of_le_of_finrank_le hw hFin.ge).symm

#print axioms x2_cotype_forced_native_kernel1444
end RectangularH3.X2
