import CyclicCommonMatrix2342
import CyclicGlobalGuard2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped BigOperators

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (V : Fin 25 → G → Fin 25 → ℂ)

theorem eval_cofactor_cancel2342 (t : RawCyclic2342 → ℂ) (i : Fin 25) (w : JIdx2320 i)
    (l : Fin 47) :
    (∑ j, eval t (nativeWeight2320 (fun p l => MvPolynomial.X (yi2342 p l)) i (Pi.single w 1) j) *
        t (yi2342 (nativeLabel i j) l)) +
    (∑ j, eval t (nativeCompensation2320 (fun p l => MvPolynomial.X (yi2342 p l)) i (Pi.single w 1) j) *
        t (yi2342 (nativeLabel (ownerNext2320 i) j) l)) = 0 := by
  have he := congrArg (eval t) (native_cofactor_relation2320 (fun p l => MvPolynomial.X (yi2342 p l)) i
    (Pi.single w 1) l)
  simp only [map_add, map_sum, map_mul, map_zero, eval_X] at he
  rw [add_comm] at he
  refine (congrArg₂ (·+·) ?_ ?_).trans he
  · exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  · exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem cyclic_common_native2342 (t : RawCyclic2342 → ℂ)
    (hs : ∀ i, Function.Injective (speed i))
    (hg : eval t (cyclicLegalGuard2342 A center speed) ≠ 0) (j : CyclicColumn2342) :
    (fun q => eval t (cyclicCommonMatrix2342 A center speed V q j)) ∈
      LinearMap.range (tangentMatrix (cyclicX2342 A center speed V t)
        (fun p l => t (yi2342 p l)) (fun p l => t (zi2342 p l))).mulVecLin := by
  obtain ⟨hθ,hε,hη,hD,hsl⟩ := cyclic_legal_eval2342 A center speed t hs hg
  have hx (i : Fin 25) (j : Fin (M i.val)) (h : Fin 25) :
      cyclicX2342 A center speed V t (nativeLabel i j) h =
        rowDirection2320 i h + (t theta2342 * t eps2342) *
          (slope2258 (A i) (center i) (speed i) (t eta2342) j * rowDirection2320 (ownerNext2320 i) h
            + t theta2342*((t eta2342*speed i j)*V i (A i j) h)) :=
    (cyclic_x_native2342 A center speed V t i j h).trans
      (congrArg (fun x => rowDirection2320 i h + (t theta2342 * t eps2342) * x)
        (cyclic_tilt_eval2342 A center speed V t i j h))
  rcases j with j | ⟨i,u,j⟩ | ⟨i,u,w⟩
  · simp only [cyclicCommonMatrix2342, cyclic_base_eval2342]
    exact tangent_column_mem2258 _ _ _ j
  · exact predecessor_head_native2320 (nativeLabel i) (rowDirection2320 i)
      (rowDirection2320 (ownerNext2320 i)) (A i) (center i) (speed i) (V i)
      eta2342 theta2342 yi2342 zi2342 t (cyclicX2342 A center speed V t)
      (t theta2342 * t eps2342) (mul_ne_zero hθ hε) hη (hs i) (hsl i) (hx i) u j (hD i u)
  · change (fun q => eval t (cyclicTailMatrix2342 A center speed V i u w q)) ∈ _
    unfold cyclicTailMatrix2342
    rw [eval_compensated_tail2320]
    exact compensated_tail_native2320 (nativeLabel i) (nativeLabel (ownerNext2320 i))
      (rowDirection2320 i) (rowDirection2320 (ownerNext2320 i)) (A i) (center i) (speed i)
      (V i) eta2342 theta2342 t (t eps2342) yi2342 zi2342 (cyclicX2342 A center speed V t)
      (fun j h => eval t (cyclicTilt2342 A center speed V (ownerNext2320 i) j h))
      hε hθ hη (hs i) (hsl i) (hx i) (cyclic_x_native2342 A center speed V t (ownerNext2320 i))
      u _ _ (hD i u) (eval_cofactor_cancel2342 t i w)

#print axioms cyclic_common_native2342
end RectangularH3.G29OneTarget
