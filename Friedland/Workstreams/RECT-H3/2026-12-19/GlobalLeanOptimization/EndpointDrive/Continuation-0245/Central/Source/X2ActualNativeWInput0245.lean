import X2NativePolyReceiver0245
import X2PhysicalKernelBasicRead0245

namespace RectangularH3.X2
open MvPolynomial
noncomputable section
variable {K G I₀ J₀ V : Type*} [Field K]
variable {B Q T W WP WC : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [Fintype I₀]

def nativeFPoly0245 (u next : G) (SY : YTopSplit0203 K B Q T next I₀ V) :
    Matrix V (Site0203 B Q T u) (NativeRing0245 K G I₀ J₀ B Q T W WP WC) := by
  classical
  exact Matrix.of (fun r l => rawGraphNumerator0245 SY (nativeYPoly0245 next)
    (nativeYPoly0245 u l) r)

theorem actual_native_f_eval0245
    (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K)
    (u next : G) (SY : YTopSplit0203 K B Q T next I₀ V)
    (hTop : Function.Bijective (frameTop0203 SY (nativeYMarked0203 (decodeNative0203 x) next)))
    (hDen : eval x (nativeYDen0245 next SY) ≠ 0) :
    ((nativeFPoly0245 u next SY).map (eval x)).mulVecLin =
      eval x (nativeYDen0245 next SY) •
        (actualNormalizedQuot0203 SY (nativeYMarked0203 (decodeNative0203 x) next) hTop).comp
          (nativeFullY0203 ((decodeNative0203 x).donor u)) := by
  classical
  have hDen' : ((rawGraphTop0245 SY (nativeYPoly0245 next)).map (eval x)).det≠0 := by
    rwa [← pivot_det_eval0203]
  have hq (F F' : (Site0203 B Q T next→K) →ₗ[K] (I₀→K))
      (e : F=F') (h : Function.Bijective (frameTop0203 SY F))
      (h' : Function.Bijective (frameTop0203 SY F')) :
      actualNormalizedQuot0203 SY F h=actualNormalizedQuot0203 SY F' h' := by
    subst F'
    rfl
  have he := hq _ _ (native_y_frame_poly0245 x next)
    (raw_graph_top_bijective0245 _ _ _ hDen') hTop
  apply (Pi.basisFun K (Site0203 B Q T u)).ext
  intro l
  rw [Pi.basisFun_apply]
  change ((nativeFPoly0245 u next SY).map (eval x)).mulVec (Pi.single l 1) =
    eval x (nativeYDen0245 next SY) •
      (actualNormalizedQuot0203 SY (nativeYMarked0203 (decodeNative0203 x) next) hTop)
        ((Matrix.of (fun r k => ((decodeNative0203 x).donor u).y k r)).mulVec (Pi.single l 1))
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  change (fun r => eval x (rawGraphNumerator0245 SY (nativeYPoly0245 next) (nativeYPoly0245 u l) r)) =
    eval x (nativeYDen0245 next SY) •
      (actualNormalizedQuot0203 SY (nativeYMarked0203 (decodeNative0203 x) next) hTop)
        (((decodeNative0203 x).donor u).y l)
  rw [raw_graph_numerator_eval0245 _ _ _ _ hDen',← pivot_det_eval0203,he]
  simp only [nativeYDen0245,nativeYPoly0245,eval_X,decodeNative0203]

variable [Fintype V] [DecidableEq V]
variable [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]

theorem actual_native_w_input0245
    (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K)
    (u next : G) (SY : YTopSplit0203 K B Q T next I₀ V)
    (hTop : Function.Bijective (frameTop0203 SY (nativeYMarked0203 (decodeNative0203 x) next)))
    (hDen : eval x (nativeYDen0245 next SY) ≠ 0)
    (p : V ↪ Site0203 B Q T u)
    (hF : (((nativeFPoly0245 u next SY).map (eval x)).submatrix id p).det≠0)
    (hs : let P := actualNormalizedQuot0203 SY (nativeYMarked0203 (decodeNative0203 x) next) hTop
      ∀ v ∈ LinearMap.ker (P.comp (nativeFullY0203 ((decodeNative0203 x).donor u))), ∀ e, v (.inr e)=0) :
    LinearMap.ker ((actualNormalizedQuot0203 SY (nativeYMarked0203 (decodeNative0203 x) next) hTop).comp
      (nativeFullY0203 ((decodeNative0203 x).donor u))) =
    (Submodule.span K (Set.range (fun l b => eval x (basicKernelPoly0245 (nativeFPoly0245 u next SY) p l b)))).map
      nativeBasicLift0203 := by
  let P := actualNormalizedQuot0203 SY (nativeYMarked0203 (decodeNative0203 x) next) hTop
  let d := eval x (nativeYDen0245 next SY)
  let Y := nativeFullY0203 ((decodeNative0203 x).donor u)
  have hE : ((nativeFPoly0245 u next SY).map (eval x)).mulVecLin = (d • P).comp Y :=
    actual_native_f_eval0245 x u next SY hTop hDen
  have hK : LinearMap.ker ((d • P).comp Y)=LinearMap.ker (P.comp Y) :=
    by
      change LinearMap.ker (d • (P.comp Y)) = LinearMap.ker (P.comp Y)
      exact LinearMap.ker_smul (P.comp Y) d (show d≠0 from hDen)
  rw [← hK]
  apply basic_kernel_native_read0245 ((decodeNative0203 x).donor u) (d • P)
    (nativeFPoly0245 u next SY) p x hE hF
  rw [hK]
  exact hs

#print axioms actual_native_f_eval0245
#print axioms actual_native_w_input0245
end
end RectangularH3.X2
