import ElevenNonself13Data
import ElevenCoreWidthOneDiagonal

namespace RectangularH3.ElevenCore
open Matrix
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

def e13SeedState (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | n+1 => (48271*e13SeedState seed n)%2147483647

def e13A (c : Fin 9) : Fin 3 := ⟨c.val/3,by have := c.isLt; omega⟩
def e13B (c : Fin 9) : Fin 3 := ⟨c.val%3,Nat.mod_lt _ (by decide)⟩

theorem e13_seed_x (j : Fin 5) (u : Fin 8) :
    e13X j u = ((e13SeedState 1 (9*j.val+u.val+1)%1009 : ℕ) : ZMod 1009) := by
  fin_cases j <;> fin_cases u <;> decide

theorem e13_seed_y (j : Fin 5) :
    e13Y j = ((e13SeedState 1 (9*(j.val+1))%1009 : ℕ) : ZMod 1009) := by
  fin_cases j <;> decide

theorem e13_seed_d (j : Fin 5) (u : Fin 8) :
    e13D j u =
      ((e13SeedState 2001 (9*j.val+u.val+1)%1009 : ℕ) : ZMod 1009) *
      ((e13SeedState 2001 (9*(j.val+1))%1009 : ℕ) : ZMod 1009) := by
  fin_cases j <;> fin_cases u <;> decide

theorem e13_actual_lower (i : Fin 2) (j : Fin 5) :
    e13L i j = e13X j ⟨6+i.val,by have := i.isLt; omega⟩*e13Y j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact reduced coefficients of the genuine nonself system after
solving the unmarked source row equations and target quotient equations. -/
def e13E : Matrix (Fin 11) (Fin 9) (ZMod 1009) := fun r c =>
  if h : r.val < 5 then
    let j : Fin 5 := ⟨r.val,h⟩
    e13J j (e13A c)*∑ u, e13X j u*e13F u (e13B c)
  else
    let i : Fin 8 := ⟨r.val-5,by have := r.isLt; omega⟩
    ∑ j, e13X j i*e13Y j*e13J j (e13A c)*e13F i (e13B c)

theorem e13_js_left : e13J * e13JS + e13JL * e13L = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem e13_fs_left : e13F * e13FS + e13FD * e13D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem e13_reduced_left : e13Inv * e13E.submatrix e13Pick id = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem e13_reduced_zero (v : Fin 9 → ZMod 1009) (h : e13E.mulVec v=0) : v=0 := by
  have hs : (e13E.submatrix e13Pick id).mulVec v=0 := by
    funext i
    exact congrFun h (e13Pick i)
  have hh := congrArg e13Inv.mulVec hs
  rw [Matrix.mulVec_mulVec,e13_reduced_left,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact hh

#print axioms e13_js_left
#print axioms e13_fs_left
#print axioms e13_reduced_zero
end RectangularH3.ElevenCore
