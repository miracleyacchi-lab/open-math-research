import GaleCells
import Mathlib.Tactic.LinearCombination
namespace RectangularH3.Four.Multirow
noncomputable section
open scoped BigOperators

def xNative1059 : Fin 7→Fin 4→ℂ := ![![(-1 : ℂ), (0 : ℂ), (-1 : ℂ), (-1 : ℂ)], ![(0 : ℂ), (0 : ℂ), (0 : ℂ), (-1 : ℂ)], ![(0 : ℂ), (1 : ℂ), (1 : ℂ), (-1 : ℂ)], ![(0 : ℂ), (-1 : ℂ), (0 : ℂ), (1 : ℂ)], ![(0 : ℂ), (1 : ℂ), (1 : ℂ), (0 : ℂ)], ![(0 : ℂ), (1 : ℂ), (0 : ℂ), (1 : ℂ)], ![(1 : ℂ), (1 : ℂ), (-1 : ℂ), (0 : ℂ)]]
def yNative1059 : Fin 7→Fin 3→ℂ := ![![(0 : ℂ), (-1 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (1 : ℂ)], ![(0 : ℂ), (0 : ℂ), (1 : ℂ)], ![(-1 : ℂ), (0 : ℂ), (1 : ℂ)], ![(0 : ℂ), (1 : ℂ), (-1 : ℂ)], ![(1 : ℂ), (0 : ℂ), (0 : ℂ)], ![(1 : ℂ), (1 : ℂ), (0 : ℂ)]]
def radial1059 (F : Fin 3→Fin 4→ℂ) : Prop :=
  ∀ q, ∑ j, yNative1059 q j * (∑ i, xNative1059 q i * F j i) = 0

theorem radial_reconstruct1059 (F : Fin 3→Fin 4→ℂ) (h : radial1059 F) :
    (F 0 0 = ((1) : ℂ)*(F 0 2) + ((3) : ℂ)*(F 1 2) + ((1) : ℂ)*(F 1 3) + ((1/2) : ℂ)*(F 2 2)) ∧
    (F 0 1 = ((-1/2) : ℂ)*(F 2 2)) ∧
    (F 0 3 = ((1/2) : ℂ)*(F 2 2)) ∧
    (F 1 0 = ((-1) : ℂ)*(F 1 2) + ((-1) : ℂ)*(F 1 3)) ∧
    (F 1 1 = ((-1) : ℂ)*(F 1 2)) ∧
    (F 2 1 = ((-1) : ℂ)*(F 2 2)) ∧
    (F 2 3 = 0) := by
  have e0 := h 0
  have x0 : xNative1059 0=![-1, 0, -1, -1] := rfl
  have y0 : yNative1059 0=![0, -1, 0] := rfl
  rw [x0,y0] at e0
  norm_num [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at e0
  have e1 := h 1
  have x1 : xNative1059 1=![0, 0, 0, -1] := rfl
  have y1 : yNative1059 1=![0, 0, 1] := rfl
  rw [x1,y1] at e1
  norm_num [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at e1
  have e2 := h 2
  have x2 : xNative1059 2=![0, 1, 1, -1] := rfl
  have y2 : yNative1059 2=![0, 0, 1] := rfl
  rw [x2,y2] at e2
  norm_num [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at e2
  have e3 := h 3
  have x3 : xNative1059 3=![0, -1, 0, 1] := rfl
  have y3 : yNative1059 3=![-1, 0, 1] := rfl
  rw [x3,y3] at e3
  norm_num [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at e3
  have e4 := h 4
  have x4 : xNative1059 4=![0, 1, 1, 0] := rfl
  have y4 : yNative1059 4=![0, 1, -1] := rfl
  rw [x4,y4] at e4
  norm_num [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at e4
  have e5 := h 5
  have x5 : xNative1059 5=![0, 1, 0, 1] := rfl
  have y5 : yNative1059 5=![1, 0, 0] := rfl
  rw [x5,y5] at e5
  norm_num [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at e5
  have e6 := h 6
  have x6 : xNative1059 6=![1, 1, -1, 0] := rfl
  have y6 : yNative1059 6=![1, 1, 0] := rfl
  rw [x6,y6] at e6
  norm_num [Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at e6
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination ((-1) : ℂ)*(e0) + ((-1) : ℂ)*(e1) + ((-3/2) : ℂ)*(e2) + ((-1/2) : ℂ)*(e3) + ((-1) : ℂ)*(e4) + ((-1/2) : ℂ)*(e5) + ((1) : ℂ)*(e6)
  · linear_combination ((1/2) : ℂ)*(e2) + ((1/2) : ℂ)*(e3) + ((1/2) : ℂ)*(e5)
  · linear_combination ((-1/2) : ℂ)*(e2) + ((-1/2) : ℂ)*(e3) + ((1/2) : ℂ)*(e5)
  · linear_combination ((1) : ℂ)*(e0)
  · linear_combination ((1) : ℂ)*(e1) + ((1) : ℂ)*(e2) + ((1) : ℂ)*(e4)
  · linear_combination ((1) : ℂ)*(e1) + ((1) : ℂ)*(e2)
  · linear_combination ((1) : ℂ)*(e1)

#print axioms radial_reconstruct1059
end
end RectangularH3.Four.Multirow
