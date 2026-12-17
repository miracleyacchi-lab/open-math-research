import SecondKernelCompose143
import SecondIndependent143
import SecondEndpoint181Marks143
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.Second
open Matrix
open scoped BigOperators
theorem grid_of_owned_rank143 {a b c r p n f L e : ℕ} [Fact p.Prime]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p)
    (hlen : c+n ≤ r)
    (owner : Fin c → Fin n)
    (hsupport : ∀ k j, (k.val*f < (j.val+1)*L ∧ j.val*L < (k.val+1)*f) ↔ owner k = j)
    (W : Matrix (Fin a × Fin b) (Fin e) (ZMod p))
    (H : Fin c → Matrix (Fin e) (Fin f) (ZMod p))
    (hW : ∀ S, (radialMatrix x y).mulVec S = 0 → ∃ u, W.mulVec u = S)
    (hH : ∀ k u, (ownArm (x (Fin.castLE (by omega : c ≤ r) k))
      (y (Fin.castLE (by omega : c ≤ r) k)) * W).mulVec u = 0 →
        ∃ v, (H k).mulVec v = u)
    (hblock : ∀ j : Fin n,
      let t : Fin r := ⟨c+j, by have := j.isLt; omega⟩
      let D : Matrix (Fin a × Fin b) ({k : Fin c // owner k = j} × Fin f) (ZMod p) :=
        fun i kd => (W * H kd.1.val) i kd.2
      ∀ u, (ownArm (x t) (y t) * D).mulVec u = 0 → u = 0) :
    GridSpan a b c r := by
  let B := fun k => W * H k
  let K := fun k u i j => (B k).mulVec u (i,j)
  apply grid_of_independent_path_blocks143 x y hlen owner hsupport K
  · exact secondSlice_basis_of_two_kernels143 x y (by omega) W H hW hH
  · intros
    simp [K]
  · intro j u hl hr k hk
    let t : Fin r := ⟨c+j, by have := j.isLt; omega⟩
    let D : Matrix (Fin a × Fin b) ({k : Fin c // owner k = j} × Fin f) (ZMod p) :=
      fun i kd => B kd.1.val i kd.2
    let v : ({k : Fin c // owner k = j} × Fin f) → ZMod p := fun kd => u kd.1.val kd.2
    have hD (q : Fin a × Fin b) : D.mulVec v q =
        sliceSum (Finset.univ.filter fun k => owner k = j) (fun k => K k (u k)) q.1 q.2 :=
      sum_owned_mulVec owner j B u q
    have hv : (ownArm (x t) (y t) * D).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec]
      funext s
      cases s with
      | inl i => simpa only [ownArm_left, hD, Pi.zero_apply, t] using hl i
      | inr l => simpa only [ownArm_right, hD, Pi.zero_apply, t] using hr l
    have hzero : v = 0 := hblock j v hv
    funext x
    exact congrFun hzero (⟨k,hk⟩,x)

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- This keeps just the literal rank certificate obligations at the
actual upper endpoint; the grid and all three arms are derived. -/
theorem endpoint181_of_actual_rank143
    (W : Matrix (Fin 13 × Fin 22) (Fin 44) (ZMod 1009))
    (H : Fin 181 → Matrix (Fin 44) (Fin 11) (ZMod 1009))
    (hW : ∀ S, (radialMatrix x181 y181).mulVec S = 0 → ∃ u, W.mulVec u = S)
    (hH : ∀ k u, (ownArm (x181 (Fin.castLE (by decide : 181 ≤ 242) k))
      (y181 (Fin.castLE (by decide : 181 ≤ 242) k)) * W).mulVec u = 0 →
        ∃ v, (H k).mulVec v = u)
    (hblock : ∀ j : Fin 61,
      let t : Fin 242 := ⟨181+j, by have := j.isLt; omega⟩
      let D : Matrix (Fin 13 × Fin 22) ({k : Fin 181 // owner181 k = j} × Fin 11) (ZMod 1009) :=
        fun i kd => (W * H kd.1.val) i kd.2
      ∀ u, (ownArm (x181 t) (y181 t) * D).mulVec u = 0 → u = 0) :
    GridSpan 13 22 181 (expected 13 22 181) := by
  rw [endpoint181_expected]
  exact grid_of_owned_rank143 x181 y181 (by decide) owner181 owner181_support W H hW hH hblock

#print axioms grid_of_owned_rank143
#print axioms endpoint181_of_actual_rank143
end RectangularH3.Second
