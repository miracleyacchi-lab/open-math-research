import EvenDivisorPaperMoment1302
namespace RectangularH3.Four.V24
open RectangularH3.EvenDivisor
open scoped BigOperators
noncomputable section

/-- The literal divided-difference sum in the old P_s basis. This gives
the needed nonzero dual weights without introducing a separate
interpolation theorem or assuming a derivative formula. -/
theorem paired_P_diff1520 {M:ℕ} (t:Fin M→ℂ) (x y:ℂ) (N:ℕ) (hN:N≤M) :
    paperP1302 t N x-paperP1302 t N y =
      (x-y)*∑ s ∈ Finset.range N,y^(N-1-s)*paperP1302 t s x := by
  induction N with
  | zero => simp [paperP_zero1302]
  | succ N ih =>
    rw [paperP_step1302 t N (by omega) x,paperP_step1302 t N (by omega) y]
    have h := ih (by omega)
    rw [Finset.sum_range_succ]
    have hh : (∑ s ∈ Finset.range N,y^(N+1-1-s)*paperP1302 t s x) =
        y*(∑ s ∈ Finset.range N,y^(N-1-s)*paperP1302 t s x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hh:=Finset.mem_range.mp hs
      rw [show N+1-1-s=(N-1-s)+1 by omega,pow_succ]
      ring
    rw [hh]
    simp only [Nat.add_sub_cancel_right,Nat.sub_self,pow_zero,one_mul]
    linear_combination y*h

/-- Every original dual weight for every original mark is nonzero if all
t_i are distinct and nonzero. No new independent choice of weights is
made: this is the very same dual moment frame already used in §6.14. -/
theorem paired_dual_weight_ne_zero1520 {M:ℕ} (t:Fin M→ℂ) (ht:Function.Injective t)
    (ht0:∀i,t i≠0) (w:Fin M→Fin M→ℂ)
    (hw:∀a:Fin M,∀s:Fin M,
      (∑j,paperP1302 t s.val (t j)*w a j)=if s=a then 1 else 0)
    (a i:Fin M) : w a i≠0 := by
  classical
  let Q (j:Fin M):ℂ:=∑ s:Fin M,t i^(M-1-s.val)*paperP1302 t s.val (t j)
  have hZ (j:Fin M) (hji:j≠i):Q j=0 := by
    have hh:=paired_P_diff1520 t (t j) (t i) M le_rfl
    rw [paperP_last1302 t j,paperP_last1302 t i,sub_self] at hh
    have h: (∑ s∈Finset.range M,t i^(M-1-s)*paperP1302 t s (t j))=0:=
      (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr (ht.ne hji))
    unfold Q
    rw [Fin.sum_univ_eq_sum_range (fun s:ℕ=>t i^(M-1-s)*paperP1302 t s (t j))]
    exact h
  have hsum : ∑ j,Q j*w a j=t i^(M-1-a.val) := by
    unfold Q
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _=∑ s:Fin M,t i^(M-1-s.val)*(∑j,paperP1302 t s.val (t j)*w a j) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro j _;ring
      _=_ := by
        simp only [hw,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
        simp
  intro hz
  have hs : (∑j,Q j*w a j)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hji:j=i
    · rw [hji,hz,mul_zero]
    · rw [hZ j hji,zero_mul]
  rw [hs] at hsum
  exact pow_ne_zero _ (ht0 i) hsum.symm

#print axioms paired_P_diff1520
#print axioms paired_dual_weight_ne_zero1520
end
end RectangularH3.Four.V24
