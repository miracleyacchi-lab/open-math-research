import G29KrylovTemporalDigits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.Krylov
open Polynomial Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Every assumption is either one recorded bound/readback or one actual
integer equality. This keeps the numeric result separate from the literal
matrix correspondence. Initial and final coordinates are explicit. -/
theorem temporal_batch_of_tapes {n m start : ℕ} (hn : n≤2208)
    (A : Matrix (Fin n) (Fin n) ℕ) (support : Fin n → Finset (Fin n))
    (W Q u : Fin n → ℕ) (obs obsCarry : ℕ)
    (v last : Fin n → ZMod 1009)
    (s : ℕ → ZMod 1009)
    (ha : ∀ i j, A i j≤1008)
    (hzero : ∀ i j, j∉support i → A i j=0)
    (hu : ∀ j, u j≤1008)
    (hW : ∀ j, W j < (2^32)^(m+1)) (hQ : ∀ j, Q j < (2^32)^m)
    (hobs : obs < (2^32)^m) (hobsQ : obsCarry < (2^32)^m)
    (hbitW : ∀ k≤m, ∀ j, digit (2^32) (W j) k≤1023)
    (hbitQ : ∀ k<m, ∀ j, digit (2^32) (Q j) k≤2^22-1)
    (hbitObs : ∀ k<m, digit (2^32) obs k≤1023)
    (hbitObsQ : ∀ k<m, digit (2^32) obsCarry k≤2^22-1)
    (hmom : ∀ k<m, s (start+k)=(digit (2^32) obs k : ZMod 1009))
    (hinit : ∀ j, (digit (2^32) (W j) 0 : ZMod 1009)=
      ((A.map (Nat.castRingHom (ZMod 1009)))^start).mulVec v j)
    (hend : ∀ j, last j=(digit (2^32) (W j) m : ZMod 1009))
    (he : ∀ i, (∑ j ∈ support i, A i j * (W j % (2^32)^m)) =
      W i / (2^32) + 1009*Q i)
    (heObs : (∑ j, u j * (W j % (2^32)^m)) = obs + 1009*obsCarry) :
    last = ((A.map (Nat.castRingHom (ZMod 1009)))^(start+m)).mulVec v ∧
      ∀ k<m, s (start+k)=moments (A.map (Nat.castRingHom (ZMod 1009)))
        (fun j => (u j : ZMod 1009)) v (start+k) := by
  let B : ℕ := 2^32
  have hB : 0<B := by decide
  let X (k : ℕ) (j : Fin n) := digit B (W j) k
  have hp (j : Fin n) : (tracePoly (fun k => X k j) m).eval B = W j%B^m := by
    have hWm : W j % B^m < B^m := Nat.mod_lt _ (pow_pos hB _)
    rw [← eval_digit_trace hB hWm, tracePoly, tracePoly]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [digit_of_prefix hB (Finset.mem_range.mp ht)]
  have ht (j : Fin n) : (tracePoly (fun k => X (k+1) j) m).eval B = W j/B := by
    have hWm : W j/B < B^m := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [B,pow_succ] using hW j)
    have hre : (fun k => X (k+1) j) = digit B (W j / B) := by
      funext k
      exact (digit_of_tail B (W j) k).symm
    rw [hre]
    exact eval_digit_trace hB hWm
  have huQ (j : Fin n) : (tracePoly (digit B (Q j)) m).eval B=Q j :=
    eval_digit_trace hB (hQ j)
  have he' := temporal_steps_of_sparse_exact hn A support ha hzero X
    (fun k j => digit B (Q j) k) hbitW hbitQ
  have hstep : ∀ k<m, (fun i => (X (k+1) i : ZMod 1009)) =
      (A.map (Nat.castRingHom (ZMod 1009))).mulVec (fun i => (X k i : ZMod 1009)) :=
    he' (fun i => by
      change (∑ j ∈ support i, A i j * (tracePoly (fun k => X k j) m).eval B) % B^m =
        ((tracePoly (fun k => X (k+1) i) m).eval B+
          1009*(tracePoly (digit B (Q i)) m).eval B) % B^m
      simp only [hp,ht,huQ]
      exact congrArg (fun z : ℕ => z%B^m) (he i))
  have hObs := observer_of_exact_pack hn u X (digit B obs) (digit B obsCarry)
    hu (fun k hk => hbitW k hk.le) hbitObs hbitObsQ
  have hread : ∀ k<m, s (start+k)=(fun j => (u j : ZMod 1009)) ⬝ᵥ (fun j => (X k j : ZMod 1009)) := by
    intro k hk
    rw [hmom k hk]
    apply hObs _ k hk
    change (∑ j, u j * (tracePoly (fun t => X t j) m).eval B) % B^m =
      ((tracePoly (digit B obs) m).eval B+1009*(tracePoly (digit B obsCarry) m).eval B) % B^m
    simp only [hp,eval_digit_trace hB hobs,eval_digit_trace hB hobsQ]
    exact congrArg (fun z : ℕ => z%B^m) heObs
  obtain ⟨hf,hm⟩ := temporal_moments_from_steps (A.map (Nat.castRingHom (ZMod 1009)))
    (fun j => (u j : ZMod 1009)) v (fun k i => (X k i : ZMod 1009)) s (funext hinit) hstep hread
  exact ⟨(funext hend).trans hf,hm⟩

#print axioms temporal_batch_of_tapes
end
end RectangularH3.Krylov
