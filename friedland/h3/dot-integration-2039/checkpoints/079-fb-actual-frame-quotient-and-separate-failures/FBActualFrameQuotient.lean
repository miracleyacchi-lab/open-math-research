import Mathlib.LinearAlgebra.Matrix.ToLin

/- Actual quotient basis extracted from an invertible moving frame, with
   radial columns fixed to be actual moving products. Source candidate. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K R E : Type*} [Field K] [Fintype R] [Fintype E]
variable [DecidableEq R] [DecidableEq E]

/-- An actual frame with radial columns indexed by R and complement E.
    H vanishes on every true radial column and is an invertible coordinate
    map on the complement. Pull back H through the actual inverse frame to
    obtain a quotient; its transpose is exactly an annihilator basis. -/
theorem actual_frame_quotient
    (M L : Matrix (R⊕E) (R⊕E) K) (H : Matrix E (R⊕E) K)
    (Cinv : Matrix E E K)
    (ml : M*L=1) (lm : L*M=1)
    (zeroRad : ∀ e r,H e (.inl r)=0)
    (cRight : H.submatrix id Sum.inr * Cinv=1)
    (cLeft : Cinv * H.submatrix id Sum.inr=1) :
    let Rad : Matrix R (R⊕E) K := M.transpose.submatrix Sum.inl id
    let N : Matrix (R⊕E) E K := (H*L).transpose
    Function.Surjective Rad.mulVec ∧ Function.Injective N.mulVec ∧
      LinearMap.range N.mulVecLin = LinearMap.ker Rad.mulVecLin := by
  dsimp only
  let Rad : Matrix R (R⊕E) K := M.transpose.submatrix Sum.inl id
  let N : Matrix (R⊕E) E K := (H*L).transpose
  let C : Matrix E E K := H.submatrix id Sum.inr
  have hML : M.transpose*L.transpose=1 := by
    rw [←Matrix.transpose_mul,lm,Matrix.transpose_one]
  have hLM : L.transpose*M.transpose=1 := by
    rw [←Matrix.transpose_mul,ml,Matrix.transpose_one]
  have hCL : C.transpose*Cinv.transpose=1 := by
    rw [←Matrix.transpose_mul]
    change (Cinv * H.submatrix id Sum.inr).transpose=1
    rw [cLeft,Matrix.transpose_one]
  have hCR : Cinv.transpose*C.transpose=1 := by
    rw [←Matrix.transpose_mul]
    change (H.submatrix id Sum.inr*Cinv).transpose=1
    rw [cRight,Matrix.transpose_one]
  have hMN : M.transpose*N=H.transpose := by
    dsimp only [N]
    rw [←Matrix.transpose_mul,Matrix.mul_assoc,lm,Matrix.mul_one]
  have injM : Function.Injective M.transpose.mulVec := by
    intro x y h
    have e := congrArg L.transpose.mulVec h
    simpa only [Matrix.mulVec_mulVec,hLM,Matrix.one_mulVec] using e
  have surM : Function.Surjective M.transpose.mulVec := by
    intro v
    refine ⟨L.transpose.mulVec v,?_⟩
    rw [Matrix.mulVec_mulVec,hML,Matrix.one_mulVec]
  have injC : Function.Injective C.transpose.mulVec := by
    intro x y h
    have e := congrArg Cinv.transpose.mulVec h
    simpa only [Matrix.mulVec_mulVec,hCR,Matrix.one_mulVec] using e
  have surC : Function.Surjective C.transpose.mulVec := by
    intro v
    refine ⟨Cinv.transpose.mulVec v,?_⟩
    rw [Matrix.mulVec_mulVec,hCL,Matrix.one_mulVec]
  have rEval (x : R⊕E→K) (i : R) : Rad.mulVec x i=M.transpose.mulVec x (.inl i) := rfl
  have hL (x : E→K) (i : R) : H.transpose.mulVec x (.inl i)=0 := by
    simp [Matrix.mulVec,dotProduct,zeroRad]
  have hR (x : E→K) (i : E) : H.transpose.mulVec x (.inr i)=C.transpose.mulVec x i := rfl
  have mN (x : E→K) : M.transpose.mulVec (N.mulVec x)=H.transpose.mulVec x := by
    rw [Matrix.mulVec_mulVec,hMN]
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨v,hv⟩ := surM (Sum.elim x (fun _=>0))
    refine ⟨v,?_⟩
    funext i
    rw [rEval,hv]
    rfl
  · intro x y h
    apply injC
    have eq := congrArg M.transpose.mulVec h
    rw [mN,mN] at eq
    funext i
    rw [←hR,←hR,eq]
  · ext x
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    constructor
    · rintro ⟨v,hv⟩
      change N.mulVec v=x at hv
      rw [←hv]
      change Rad.mulVec (N.mulVec v)=0
      funext i
      rw [rEval,mN,hL]
      rfl
    · intro hx
      change Rad.mulVec x=0 at hx
      obtain ⟨v,hv⟩ := surC (fun i=>M.transpose.mulVec x (.inr i))
      refine ⟨v,?_⟩
      change N.mulVec v=x
      apply injM
      rw [mN]
      funext i
      rcases i with i|i
      · rw [hL,←rEval,hx]
        rfl
      · rw [hR,hv]

#print axioms actual_frame_quotient
end RectangularH3.FBOriginalV24
