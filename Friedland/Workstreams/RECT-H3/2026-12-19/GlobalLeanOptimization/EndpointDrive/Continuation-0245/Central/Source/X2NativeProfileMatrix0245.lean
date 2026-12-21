import X2ActualNativeRankRead0245

namespace RectangularH3.X2
open MvPolynomial RectangularH3.X1
noncomputable section
variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [Fintype I₀] [Fintype J₀]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

def nativeProfileMatrix0245
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J) (s : Finset (rawBasic0134 (B:=B))) :
    Matrix (I×J) (AllAugMarks0203 (J:=J) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j s)
      (NativeRing0245 K G I₀ J₀ B Q T W WP WC) := by
  classical
  exact Matrix.of fun r m => (actualH0MarkNumerator0203 (nativeProjectedPolynomial0245 g p SY SZ) i j s m).1 r

omit [DecidableEq (rawBasic0134 (B:=B))] in
theorem native_profile_rank_read0245
    (x : Coord0245 G I₀ J₀ B Q T W WP WC→K)
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 (decodeNative0203 x) g p SY SZ)
    (hY : eval x (nativeYDen0245 g SY) ≠ 0) (hZ : eval x (nativeZDen0245 g p SZ) ≠ 0)
    (s : Finset (rawBasic0134 (B:=B))) :
    ((nativeProfileMatrix0245 g p i j SY SZ s).map (eval x)).rank =
      (normalizedFullFree0203 (decodeNative0203 x) g p i j SY SZ h s).rank := by
  classical
  let P := nativeProjectedPolynomial0245 (W:=W) (WP:=WP) (WC:=WC) g p SY SZ
  have hi : Function.Injective ((P.donor i).evalAt x).slope := by
    simpa [P,nativeProjectedPolynomial0245,LiteralDonor0134.evalAt,decodeNative0203]
      using h.slopeDistinct i
  have hj : Function.Injective ((P.donor j).evalAt x).slope := by
    simpa [P,nativeProjectedPolynomial0245,LiteralDonor0134.evalAt,decodeNative0203]
      using h.slopeDistinct j
  have ha : ∀ l : B j,((P.donor j).evalAt x).slope (.inl l) ≠ eval x (P.anchor j) := by
    simpa [P,nativeProjectedPolynomial0245,LiteralDonor0134.evalAt,decodeNative0203]
      using h.anchorOffBasic j
  unfold nativeProfileMatrix0245
  rw [actual_h0_numerator_rank0203 P x i j s hi hj ha]
  rw [eval_native_projected_polynomial0245 x g p SY SZ h hY hZ]
  exact whole_free_scale_factors_rank0245 _ _ _ hY hZ i j s

#print axioms native_profile_rank_read0245
end
end RectangularH3.X2
