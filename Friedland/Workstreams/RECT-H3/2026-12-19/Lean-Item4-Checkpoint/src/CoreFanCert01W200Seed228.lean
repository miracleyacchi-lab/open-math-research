import CoreFanCert01W200Lift223
import CoreFanSeedFrame228

namespace RectangularH3.FortyEight.SmallWide.Certificate01W200
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153
open scoped BigOperators

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
abbrev ζ := CoreMarkIndex226 6 9 1
def sx (l : Fin 6) (i : Fin 9) : ℂ := xInt l i
def sy (l : Fin 6) (j : Fin 1) : ℂ := yInt l j
def tx (l : Fin 6) (i : Fin 9) : ℂ := xtInt l i
def ty (l : Fin 6) (j : Fin 1) : ℂ := ytInt l j
def zs : ζ → ℂ := coreMarks226 sx sy
def zt : ζ → ℂ := coreMarks226 tx ty

theorem seedCanonicalRank :
    Function.Injective (coreOrderedMatrix151 (k := 6) sx sy (coreMarkF227 e zt)
      (orderedExtra157 true id sy ((coreMarkFrame226 e).map (eval zt)))).mulVec := by
  obtain ⟨L,_,_,hL,hR⟩ := actualLift
  let g := Int.castRingHom ℂ
  let C := (coreMarkFrame226 e).map (eval zt)
  have hm : coreMarkRows226.map (eval zt) = target.map g := by
    rw [zt,core_mark_rows_eval226]
    ext l ij
    simp [target,tx,ty,g]
  have hP : (pivotLeft (target.map g) e).det ≠ 0 :=
    core_pivot_nonzero_of_mod223 target e pilotPreconditions.1
  have hC : Function.Injective C.mulVec ∧
      C.mulVecLin.range = (target.map g).mulVecLin.ker := by
    change Function.Injective ((coreMarkFrame226 e).map (eval zt)).mulVec ∧ _
    simp only [coreMarkFrame226,rawKernelFrame_map,hm,C]
    exact rawKernelFrame_exact _ e hP
  have hcols : cols = id := funext fun _ => Subsingleton.elim _ _
  rw [coreOrderedMatrix_map151, hcols] at hR
  have hx : (fun l i d => g (orderedExtra157 true id yInt L l i d)) =
      orderedExtra157 true id sy (L.map g) := by
    funext l i d
    simp [orderedExtra157, g, sy, Matrix.map_apply]
  rw [hx] at hR
  have he := core_seed_canonical_rank228 (k := 6) sx sy (L.map g) C true
    (by rw [hC.2,hL]) hC.1 hR
  exact he

theorem pilotChartOpen : Contact.Generic (fun z : ζ → ℂ =>
    Function.Injective (coreOrderedMatrix151 (k := 6)
      (coreEvalX227 z) (coreEvalY227 z) (coreMarkF227 e z)
      (fun l i d => ∑ j, coreEvalY227 z l j * coreMarkF227 e z i j d)).mulVec) := by
  have hx : xInt=xtInt := by
    funext l i
    revert l i
    decide +kernel
  have hy : yInt=ytInt := by
    funext l j
    revert l j
    decide +kernel
  have h : zt=zs := by
    funext u
    rcases u with ⟨l,i⟩ | ⟨l,j⟩
    · change (xtInt l i : ℂ) = (xInt l i : ℂ)
      rw [hx]
    · change (ytInt l j : ℂ) = (yInt l j : ℂ)
      rw [hy]
  apply core_mark_diag_open227 e zs
  have hr := seedCanonicalRank
  rw [h] at hr
  exact hr

#print axioms pilotChartOpen
end RectangularH3.FortyEight.SmallWide.Certificate01W200
