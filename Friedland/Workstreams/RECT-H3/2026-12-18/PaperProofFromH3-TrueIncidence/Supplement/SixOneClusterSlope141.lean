import SixOneCommonCandidate140
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The literal two-full-source slope collision: remove only the one
within-cluster factor η, rather than substituting zero into an uncleared
rational expression. The normalized kernel weights are fixed. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
open Polynomial
noncomputable section

variable {F J G : Type*} [Field F] [DecidableEq G]

def clusterSlope (g : J → G) (center : G → F) (u : J → F) (η : F) (i : J) :=
  center (g i)+η*u i

def clusterVel (g : J → G) (v : J → F) (dest : G) (j : J) : F :=
  if g j=dest then v j else 0

def clusterDen (g : J → G) (center : G → F) (u : J → F) (i j : J) : Polynomial F :=
  if g j=g i then C (u j-u i)
  else C (center (g j)-center (g i)) + X*C (u j-u i)

def clusterNum (g : J → G) (v : J → F) (dest : G) (i j : J) : Polynomial F :=
  let d := clusterVel g v dest j-clusterVel g v dest i
  if g j=g i then C d else X*C d

theorem clusterDen_zero_ne (g : J → G) (center : G → F) (u : J → F)
    (hc : Function.Injective center) (hu : Function.Injective u) {i j : J} (hij : j≠i) :
    (clusterDen g center u i j).eval 0≠0 := by
  by_cases h : g j=g i
  · simpa [clusterDen,h] using sub_ne_zero.mpr (hu.ne hij)
  · simpa [clusterDen,h] using sub_ne_zero.mpr (hc.ne h)

theorem cluster_ratio_eq (g : J → G) (center : G → F) (u v : J → F)
    (dest : G) (i j : J) {η : F} (hη : η≠0) :
    (clusterNum g v dest i j).eval η/(clusterDen g center u i j).eval η =
      (η*clusterVel g v dest j-η*clusterVel g v dest i)/
        (clusterSlope g center u η j-clusterSlope g center u η i) := by
  by_cases h : g j=g i
  · have hd : clusterSlope g center u η j-clusterSlope g center u η i=η*(u j-u i) := by
      unfold clusterSlope
      rw [h]
      ring
    rw [hd,← mul_sub,mul_div_mul_left _ _ hη]
    simp [clusterNum,clusterDen,h]
  · have hd : clusterSlope g center u η j-clusterSlope g center u η i=
      center (g j)-center (g i)+η*(u j-u i) := by unfold clusterSlope; ring
    rw [hd,← mul_sub]
    simp only [clusterNum,clusterDen,h,if_false,eval_mul,eval_X,eval_C,eval_add]

theorem cluster_slope_distinct_of_den (g : J → G) (center : G → F) (u : J → F)
    (i j : J) {η : F} (hη : η≠0) (hD : (clusterDen g center u i j).eval η≠0) :
    clusterSlope g center u η j-clusterSlope g center u η i≠0 := by
  by_cases h : g j=g i
  · have hd : clusterSlope g center u η j-clusterSlope g center u η i=η*(u j-u i) := by
      unfold clusterSlope
      rw [h]
      ring
    rw [hd]
    exact mul_ne_zero hη (by simpa [clusterDen,h] using hD)
  · have hd : clusterSlope g center u η j-clusterSlope g center u η i=
      center (g j)-center (g i)+η*(u j-u i) := by unfold clusterSlope; ring
    rw [hd]
    simpa [clusterDen,h, mul_comm] using hD

def clusterLimitFactor (g : J → G) (u v : J → F) (dest : G) (i j : J) : F :=
  if g j=g i ∧ g i=dest then (v j-v i)/(u j-u i) else 0

theorem cluster_ratio_zero (g : J → G) (center : G → F) (u v : J → F)
    (dest : G) (i j : J) :
    (clusterNum g v dest i j).eval 0/(clusterDen g center u i j).eval 0 =
      clusterLimitFactor g u v dest i j := by
  by_cases h : g j=g i
  · by_cases hf : g i=dest
    · simp [clusterNum,clusterDen,clusterVel,clusterLimitFactor,h,hf]
    · simp [clusterNum,clusterDen,clusterVel,clusterLimitFactor,h,hf]
  · simp [clusterNum,clusterLimitFactor,h]

variable {n d : ℕ}

def clusterPolyRow (g : J → G) (center : G → F) (u v : J → F) (dest : G)
    (i : J) (labels : Fin (n+1) → J) (w : Fin (n+1) → F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) : Polynomial F :=
  clearPivotPartial (fun j => clusterDen g center u i (labels j))
    (fun j => C (w j)) (fun j => clusterNum g v dest i (labels j)) 0
    (fun j b => C (Y j b)) a

def clusterPolyGuard (g : J → G) (center : G → F) (u : J → F)
    (i : J) (labels : Fin (n+1) → J) : Polynomial F :=
  ∏ j,clusterDen g center u i (labels j)

theorem clusterGuard_at_zero (g : J → G) (center : G → F) (u : J → F)
    (hc : Function.Injective center) (hu : Function.Injective u)
    (i : J) (labels : Fin (n+1) → J) (hi : ∀ j,labels j≠i) :
    (clusterPolyGuard g center u i labels).eval 0≠0 := by
  unfold clusterPolyGuard
  rw [eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => clusterDen_zero_ne g center u hc hu (hi j)

theorem clusterPolyRow_at (g : J → G) (center : G → F) (u v : J → F) (dest : G)
    (i : J) (labels : Fin (n+1) → J) (w : Fin (n+1) → F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) (η : F)
    (hG : (clusterPolyGuard g center u i labels).eval η≠0) :
    (clusterPolyRow g center u v dest i labels w Y a).eval η =
      (clusterPolyGuard g center u i labels).eval η *
        ∑ j,w j*((clusterNum g v dest i (labels j)).eval η/
          (clusterDen g center u i (labels j)).eval η)*Y j a := by
  have hd : ∀ j,(clusterDen g center u i (labels j)).eval η≠0 := by
    unfold clusterPolyGuard at hG
    rw [eval_prod] at hG
    exact fun j => Finset.prod_ne_zero_iff.mp hG j (Finset.mem_univ j)
  unfold clusterPolyRow clusterPolyGuard
  rw [eval_prod]
  change (evalRingHom η) (clearPivotPartial _ _ _ _ _ _) = _
  rw [clearPivotPartial_map]
  change clearPivotPartial (fun j => (clusterDen g center u i (labels j)).eval η)
    (fun j => (C (w j)).eval η)
    (fun j => (clusterNum g v dest i (labels j)).eval η) ((0:Polynomial F).eval η)
    (fun j b => (C (Y j b)).eval η) a = _
  rw [clearPivotPartial_eq _ _ _ _ _ _ hd]
  simp only [eval_C,eval_zero,sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem clusterPolyRow_literal (g : J → G) (center : G → F) (u v : J → F) (dest : G)
    (i : J) (labels : Fin (n+1) → J) (w : Fin (n+1) → F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) (η : F) (hη : η≠0)
    (hG : (clusterPolyGuard g center u i labels).eval η≠0) :
    (clusterPolyRow g center u v dest i labels w Y a).eval η =
      (clusterPolyGuard g center u i labels).eval η *
        ∑ j,w j*((η*clusterVel g v dest (labels j)-η*clusterVel g v dest i)/
          (clusterSlope g center u η (labels j)-clusterSlope g center u η i))*Y j a := by
  rw [clusterPolyRow_at g center u v dest i labels w Y a η hG]
  simp_rw [cluster_ratio_eq g center u v dest i _ hη]

theorem clusterPolyRow_limit (g : J → G) (center : G → F) (u v : J → F) (dest : G)
    (i : J) (labels : Fin (n+1) → J) (w : Fin (n+1) → F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d)
    (hG : (clusterPolyGuard g center u i labels).eval 0≠0) :
    (clusterPolyRow g center u v dest i labels w Y a).eval 0 =
      (clusterPolyGuard g center u i labels).eval 0 *
        ∑ j,w j*clusterLimitFactor g u v dest i (labels j)*Y j a := by
  rw [clusterPolyRow_at g center u v dest i labels w Y a 0 hG]
  simp_rw [cluster_ratio_zero g center u v dest i _]

theorem clusterPolyRow_limit_other (g : J → G) (center : G → F) (u v : J → F) (dest : G)
    (i : J) (labels : Fin (n+1) → J) (w : Fin (n+1) → F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) (ht : g i≠dest)
    (hG : (clusterPolyGuard g center u i labels).eval 0≠0) :
    (clusterPolyRow g center u v dest i labels w Y a).eval 0=0 := by
  rw [clusterPolyRow_limit g center u v dest i labels w Y a hG]
  simp [clusterLimitFactor,ht]

#print axioms clusterPolyRow_literal
#print axioms clusterPolyRow_limit
#print axioms clusterPolyRow_limit_other
end
end RectangularH3.FirstAxes.SixOne
