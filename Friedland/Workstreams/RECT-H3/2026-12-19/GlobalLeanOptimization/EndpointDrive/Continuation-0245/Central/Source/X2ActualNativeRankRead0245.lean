import X2NativePolyReceiver0245
import X2WholeFreeScale0245
import X2ActualH0Numerator0203
import X2NormalizedFullFreeAction0203

namespace RectangularH3.X2
open MvPolynomial RectangularH3.X1
noncomputable section
variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [Fintype I₀] [Fintype J₀]

abbrev Coord0245 (G I₀ J₀ : Type*) (B Q T W WP WC : G→Type*) :=
  NativeCoord0203 G I₀ J₀ B Q T W WP WC

private theorem literal_quot_congr0245 {V T U L : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T]
    [AddCommGroup U] [Module K U] [AddCommGroup L] [Module K L]
    (S : V ≃ₗ[K] T × U) (f f' : L →ₗ[K] V) (e : f=f')
    (hf : Function.Bijective (frameTop0203 S f))
    (hf' : Function.Bijective (frameTop0203 S f')) :
    actualNormalizedQuot0203 S f hf = actualNormalizedQuot0203 S f' hf' := by
  subst f'
  rfl

theorem eval_native_projected_polynomial0245
    (x : Coord0245 G I₀ J₀ B Q T W WP WC→K)
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 (decodeNative0203 x) g p SY SZ)
    (hY : eval x (nativeYDen0245 g SY) ≠ 0) (hZ : eval x (nativeZDen0245 g p SZ) ≠ 0) :
    (nativeProjectedPolynomial0245 g p SY SZ).evalRecord0203 x =
      (normalizedPhysicalRow0203 (decodeNative0203 x) g p SY SZ h).scaleFactors0245
        (eval x (nativeYDen0245 g SY)) (eval x (nativeZDen0245 g p SZ)) := by
  classical
  have hY' : ((rawGraphTop0245 SY (nativeYPoly0245 g)).map (eval x)).det≠0 := by
    rwa [← pivot_det_eval0203]
  have hZ' : ((rawGraphTop0245 SZ (nativeJoinedZPoly0245 g p)).map (eval x)).det≠0 := by
    rwa [← pivot_det_eval0203]
  have yRead (u : G) (l : Site0203 B Q T u) :
      (fun r => eval x (rawGraphNumerator0245 SY (nativeYPoly0245 g) (nativeYPoly0245 u l) r)) =
        eval x (nativeYDen0245 g SY) •
          actualNormalizedQuot0203 SY (nativeYMarked0203 (decodeNative0203 x) g) h.yTop
            ((decodeNative0203 x).donor u |>.y l) := by
    have hq := literal_quot_congr0245 SY _ _ (native_y_frame_poly0245 x g)
      (raw_graph_top_bijective0245 SY (nativeYPoly0245 g) x hY') h.yTop
    rw [raw_graph_numerator_eval0245 _ _ _ _ hY', ← pivot_det_eval0203, hq]
    simp only [nativeYDen0245,nativeYPoly0245,eval_X,decodeNative0203]
  have zRead (u : G) (l : Site0203 B Q T u) :
      (fun r => eval x (rawGraphNumerator0245 SZ (nativeJoinedZPoly0245 g p) (nativeZPoly0245 u l) r)) =
        eval x (nativeZDen0245 g p SZ) •
          actualNormalizedQuot0203 SZ (nativeZUsed0203 (decodeNative0203 x) g p) h.zTop
            ((decodeNative0203 x).donor u |>.z l) := by
    have hq := literal_quot_congr0245 SZ _ _ (native_z_frame_poly0245 x g p)
      (raw_graph_top_bijective0245 SZ (nativeJoinedZPoly0245 g p) x hZ') h.zTop
    rw [raw_graph_numerator_eval0245 _ _ _ _ hZ', ← pivot_det_eval0203, hq]
    simp only [nativeZDen0245,nativeZPoly0245,eval_X,decodeNative0203]
  simp only [nativeProjectedPolynomial0245,X2RawReceiver0134.evalRecord0203,
    LiteralDonor0134.evalAt,normalizedPhysicalRow0203,X2RawReceiver0134.scaleFactors0245,
    LiteralDonor0134.project,LiteralDonor0134.scaleYZ0203,eval_X,decodeNative0203,Function.comp_apply]
  congr 1
  funext u
  congr 1
  · funext l
    exact yRead u l
  · funext l
    exact zRead u l

#print axioms eval_native_projected_polynomial0245
end
end RectangularH3.X2
