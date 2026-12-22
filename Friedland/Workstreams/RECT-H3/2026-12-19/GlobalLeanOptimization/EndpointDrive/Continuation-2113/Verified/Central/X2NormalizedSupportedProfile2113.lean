import X2NormalizedFullFreeAction0203

namespace RectangularH3.X2
open RectangularH3.X1

variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)] [Fintype J]

private theorem same_native_quot2113 {E V X Y : Type*}
    [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (S : V ≃ₗ[K] X × Y) (P Q : E →ₗ[K] V) (he : P = Q)
    (hP : Function.Bijective (frameTop0203 S P))
    (hQ : Function.Bijective (frameTop0203 S Q)) :
    actualNormalizedQuot0203 S P hP = actualNormalizedQuot0203 S Q hQ := by
  subst Q
  rfl

/-- The actual normalized H₀ and all chosen basic columns are determined
by those owners' original data and the two used receiver frames. The
previous owner's y-frame is not required merely to preserve z pivot. -/
theorem x2_normalized_supported_profile2113
    (A R : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (hA : NativePivotGuard0203 A g p SY SZ)
    (hR : NativePivotGuard0203 R g p SY SZ)
    (s : Finset (rawBasic0134 (B:=B)))
    (hY : nativeYMarked0203 R g = nativeYMarked0203 A g)
    (hZ : nativeZUsed0203 R g p = nativeZUsed0203 A g p)
    (hi : R.donor i = A.donor i) (hj : R.donor j = A.donor j)
    (hwi : R.w i = A.w i) (hwpi : R.wp i = A.wp i)
    (hwj : R.w j = A.w j) (hwcj : R.wc j = A.wc j)
    (haj : R.anchor j = A.anchor j)
    (hS : ∀ l ∈ s,(R.donor l.1).y (.inl l.2) = (A.donor l.1).y (.inl l.2)) :
    normalizedFullFree0203 R g p i j SY SZ hR s =
      normalizedFullFree0203 A g p i j SY SZ hA s := by
  have hP := same_native_quot2113 SY _ _ hY hR.yTop hA.yTop
  have hQ := same_native_quot2113 SZ _ _ hZ hR.zTop hA.zTop
  let V := normalizedPhysicalRow0203 R g p SY SZ hR
  let U := normalizedPhysicalRow0203 A g p SY SZ hA
  have hD (u : G) (hu : R.donor u = A.donor u) : V.donor u = U.donor u := by
    change (R.donor u).project _ _ = (A.donor u).project _ _
    rw [hP,hQ,hu]
  have hCore : V.core i j = U.core i j := by
    change literalCoreColumn0134 (V.donor i) (V.donor j)
      (R.w i) (R.wp i) (R.anchor j) (R.w j) (R.wc j) =
      literalCoreColumn0134 (U.donor i) (U.donor j)
      (A.w i) (A.wp i) (A.anchor j) (A.w j) (A.wc j)
    rw [hD i hi,hD j hj,hwi,hwpi,hwj,hwcj,haj]
  have hFree (l : rawBasic0134 (B:=B)) (hl : l ∈ s) : V.freeBasicY l = U.freeBasicY l := by
    change actualNormalizedQuot0203 SY (nativeYMarked0203 R g) hR.yTop ((R.donor l.1).y (.inl l.2)) =
      actualNormalizedQuot0203 SY (nativeYMarked0203 A g) hA.yTop ((A.donor l.1).y (.inl l.2))
    rw [hP,hS l hl]
  funext r c
  change augmentedFreeThird0134 (V.core i j) V.freeBasicY s r c =
    augmentedFreeThird0134 (U.core i j) U.freeBasicY s r c
  cases c with
  | inl c => exact congrFun (congrFun hCore c) r
  | inr c =>
    change freeThirdColumn0134 (V.freeBasicY c.1.val) (Pi.basisFun K J c.2) r =
      freeThirdColumn0134 (U.freeBasicY c.1.val) (Pi.basisFun K J c.2) r
    rw [hFree c.1.val c.1.property]

#print axioms x2_normalized_supported_profile2113
end RectangularH3.X2
