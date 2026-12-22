import X2LiteralYRank2033
import X2PhysicalProjectionAlign2033
import X2NormalizedFullFreeAction0203

namespace RectangularH3.X2
open RectangularH3.X1 LinearMap

variable {K G I₀ J₀ I J I' : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype J]

/-- Transport the complete native H₀ profile to the actual physical
receiver P, preserving precisely the same marks and native z projection.
No native y-slot is independently replaced by an abstract quotient
witness. -/
theorem x2_native_physical_rank2113
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (hPiv : NativePivotGuard0203 A g p SY SZ)
    (P : (I₀→K) →ₗ[K] (I'→K)) (hP : Function.Surjective P)
    (hKer : P.ker = (nativeYMarked0203 A g).range)
    (s : Finset (rawBasic0134 (B:=B))) :
    let Z := actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) hPiv.zTop
    let D : X2RawReceiver0134 K G I' J B Q T W WP WC :=
      ⟨fun u => (A.donor u).project P Z,A.w,A.wp,A.wc,A.anchor⟩
    (normalizedFullFree0203 A g p i j SY SZ hPiv s).rank =
      (augmentedFreeThird0134 (D.core i j) D.freeBasicY s).rank := by
  intro Z D
  let R := normalizedPhysicalRow0203 A g p SY SZ hPiv
  obtain ⟨E,hE⟩ := x2_physical_projection_align2033 SY (nativeYMarked0203 A g)
    hPiv.yTop P hP hKer
  have hD : R.yProject2033 E.toLinearMap = D := by
    change (⟨fun u => (((A.donor u).project
        (actualNormalizedQuot0203 SY (nativeYMarked0203 A g) hPiv.yTop) Z).project E.toLinearMap LinearMap.id),
      A.w,A.wp,A.wc,A.anchor⟩ : X2RawReceiver0134 K G I' J B Q T W WP WC) =
      ⟨fun u => (A.donor u).project P Z,A.w,A.wp,A.wc,A.anchor⟩
    congr 1
    funext u
    unfold LiteralDonor0134.project
    congr 1
    funext l
    exact congrArg (fun L : (I₀→K) →ₗ[K] (I'→K) => L ((A.donor u).y l)) hE
  change (augmentedFreeThird0134 (R.core i j) R.freeBasicY s).rank =
    (augmentedFreeThird0134 (D.core i j) D.freeBasicY s).rank
  rw [← hD,x2_literal_profile_y_rank2033 R E.toLinearMap E.injective i j s]

#print axioms x2_native_physical_rank2113
end RectangularH3.X2
