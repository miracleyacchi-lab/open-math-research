import Mathlib

/-! The four-vector cross block can be checked by an a-dimensional
commutator. The shears and the two left inverse identities are explicit,
and no nonsingularity assumption about the full cross block is used. -/
namespace ResearchVerification.Friedland.Submission.CrossCommutator

section Linear
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem subtract_pair (P Q : V →ₗ[K] V) (s : K)
    (x y u v : V) (h : P x + Q y = 0) (h' : P u + Q v = 0) :
    P (x - s • u) + Q (y - s • v) = 0 := by
  simp only [map_sub,map_smul]
  calc
    P x - s • P u + (Q y - s • Q v) =
        (P x + Q y) - s • (P u + Q v) := by rw [smul_add]; abel
    _ = 0 := by rw [h,h',smul_zero,sub_zero]

theorem normalize_pair (P Q : V →ₗ[K] V) (s : K)
    (x y : V) (h : P x + Q y = 0) :
    (P + s • Q) x + Q (y - s • x) = 0 := by
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_sub,map_smul]
  calc
    P x + s • Q x + (Q y - s • Q x) = P x + Q y := by abel
    _ = 0 := h

theorem solve_pair (P Q L : V →ₗ[K] V)
    (hL : ∀ x, L (P x) = x) (x y : V) (h : P x + Q y = 0) :
    x = -(L (Q y)) := by
  have hh := congrArg L h
  rw [map_add,hL,map_zero] at hh
  calc
    x = (x + L (Q y)) - L (Q y) := by abel
    _ = -(L (Q y)) := by rw [hh,zero_sub]

theorem cross_kernel (P0 P1 Q0 Q1 L M : V →ₗ[K] V) (s t : K)
    (hL : ∀ x, L ((P0+s • P1) x) = x)
    (hM : ∀ x, M ((Q0+t • Q1) x) = x)
    (hcomm : ∀ x, L (P1 (M (Q1 x))) = M (Q1 (L (P1 x))) → x = 0)
    (f00 f01 f10 f11 : V)
    (hb0 : P0 f00 + P1 f10 = 0) (hb1 : P0 f01 + P1 f11 = 0)
    (hc0 : Q0 f00 + Q1 f01 = 0) (hc1 : Q0 f10 + Q1 f11 = 0) :
    f00 = 0 ∧ f01 = 0 ∧ f10 = 0 ∧ f11 = 0 := by
  let u10 := f10 - s • f00
  let u11 := f11 - s • f01
  have hb0' : (P0+s • P1) f00 + P1 u10 = 0 :=
    normalize_pair P0 P1 s f00 f10 hb0
  have hb1' : (P0+s • P1) f01 + P1 u11 = 0 :=
    normalize_pair P0 P1 s f01 f11 hb1
  have hc1' : Q0 u10 + Q1 u11 = 0 :=
    subtract_pair Q0 Q1 s f10 f11 f00 f01 hc1 hc0
  let g01 := f01 - t • f00
  let g11 := u11 - t • u10
  have hb1'' : (P0+s • P1) g01 + P1 g11 = 0 :=
    subtract_pair (P0+s • P1) P1 t f01 u11 f00 u10 hb1' hb0'
  have hc0' : (Q0+t • Q1) f00 + Q1 g01 = 0 :=
    normalize_pair Q0 Q1 t f00 f01 hc0
  have hc1'' : (Q0+t • Q1) u10 + Q1 g11 = 0 :=
    normalize_pair Q0 Q1 t u10 u11 hc1'
  have h00A := solve_pair (P0+s • P1) P1 L hL f00 u10 hb0'
  have h01A := solve_pair (P0+s • P1) P1 L hL g01 g11 hb1''
  have h00B := solve_pair (Q0+t • Q1) Q1 M hM f00 g01 hc0'
  have h10B := solve_pair (Q0+t • Q1) Q1 M hM u10 g11 hc1''
  have hAB : L (P1 (M (Q1 g11))) = M (Q1 (L (P1 g11))) := by
    rw [h10B,map_neg,map_neg,neg_neg] at h00A
    rw [h01A,map_neg,map_neg,neg_neg] at h00B
    exact h00A.symm.trans h00B
  have hg11 := hcomm g11 hAB
  have hg01 : g01 = 0 := by rw [h01A,hg11]; simp
  have hu10 : u10 = 0 := by rw [h10B,hg11]; simp
  have hf00 : f00 = 0 := by rw [h00A,hu10]; simp
  have hf01 : f01 = 0 := by simpa [g01,hf00] using hg01
  have hf10 : f10 = 0 := by simpa [u10,hf00] using hu10
  have hf11 : f11 = 0 := by simpa [g11,u10,u11,hf00,hf01,hf10] using hg11
  exact ⟨hf00,hf01,hf10,hf11⟩
end Linear

section Matrix
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
open Matrix

theorem normalized_action (P Q : Matrix I I K) (s : K) (v : I → K) :
    (P+s • Q).mulVec v = P.mulVec v + s • Q.mulVec v := by
  funext i
  simp [Matrix.mulVec,dotProduct,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem difference_action (A B : Matrix I I K) (v : I → K) :
    (A-B).mulVec v = A.mulVec v - B.mulVec v := by
  funext i
  simp [Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]

theorem matrix_cross_kernel (P0 P1 Q0 Q1 L M : Matrix I I K) (s t : K)
    (hL : L*(P0+s • P1)=1) (hM : M*(Q0+t • Q1)=1)
    (hcomm : ∀ v : I → K,
      ((L*P1*(M*Q1))-(M*Q1*(L*P1))).mulVec v = 0 → v = 0)
    (f00 f01 f10 f11 : I → K)
    (hb0 : P0.mulVec f00 + P1.mulVec f10 = 0)
    (hb1 : P0.mulVec f01 + P1.mulVec f11 = 0)
    (hc0 : Q0.mulVec f00 + Q1.mulVec f01 = 0)
    (hc1 : Q0.mulVec f10 + Q1.mulVec f11 = 0) :
    f00 = 0 ∧ f01 = 0 ∧ f10 = 0 ∧ f11 = 0 := by
  apply cross_kernel P0.mulVecLin P1.mulVecLin Q0.mulVecLin Q1.mulVecLin
    L.mulVecLin M.mulVecLin s t _ _ _ f00 f01 f10 f11 hb0 hb1 hc0 hc1
  · intro v
    change L.mulVec (P0.mulVec v + s • P1.mulVec v) = v
    rw [← normalized_action,Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
  · intro v
    change M.mulVec (Q0.mulVec v + t • Q1.mulVec v) = v
    rw [← normalized_action,Matrix.mulVec_mulVec,hM,Matrix.one_mulVec]
  · intro v hv
    change L.mulVec (P1.mulVec (M.mulVec (Q1.mulVec v))) =
      M.mulVec (Q1.mulVec (L.mulVec (P1.mulVec v))) at hv
    apply hcomm v
    simp only [difference_action,← Matrix.mulVec_mulVec]
    exact sub_eq_zero.mpr hv

theorem kernel_of_left_inverse (A B : Matrix I I K) (h : B*A=1)
    (v : I → K) (hv : A.mulVec v = 0) : v = 0 := by
  have hh := congrArg B.mulVec hv
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact hh
end Matrix
end ResearchVerification.Friedland.Submission.CrossCommutator
