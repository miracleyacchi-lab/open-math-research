import Mathlib.LinearAlgebra.Matrix.ToLin
namespace RectangularH3.FAOriginalQR2039
open Matrix
open scoped BigOperators
theorem literal_option_columns_onto2039 {K R R0 C C0:Type*} [Field K] [Fintype C] [Fintype C0]
    (row:R↪R0) (col:C0→Option C) (M:Matrix R C K) (L:Matrix R0 C0 K)
    (read:∀r c,L (row r) c=match col c with | some d=>M r d | none=>0)
    (onto:Function.Surjective L.mulVec) : Function.Surjective M.mulVec := by
  classical
  intro target
  let T:R0→K:=fun r0=>if h:∃r:R,row r=r0 then target (Classical.choose h) else 0
  have Tread (r:R):T (row r)=target r := by
    have h:∃s:R,row s=row r:=⟨r,rfl⟩
    have he:row (Classical.choose h)=row r:=Classical.choose_spec h
    change (if h:∃s:R,row s=row r then target (Classical.choose h) else 0)=target r
    rw [dif_pos h]
    exact congrArg target (row.injective he)
  obtain ⟨v,hv⟩:=onto T
  let w:C→K:=fun c=>∑ d:C0,if col d=some c then v d else 0
  refine ⟨w,?_⟩
  funext r
  have sum : (∑ c:C,M r c*w c)=∑ d:C0,L (row r) d*v d := by
    simp only [w,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    cases hd:col d with
    | none =>
      have z:L (row r) d=0:=by simpa only [hd] using read r d
      simp [hd,z]
    | some c =>
      have e:L (row r) d=M r c:=by simpa only [hd] using read r d
      rw [e,Finset.sum_eq_single c]
      · simp [hd]
      · intro b _ ne
        have hb:c≠b:=Ne.symm ne
        simp [hd,hb]
      · simp
  change (∑ c:C,M r c*w c)=target r
  rw [sum]
  exact (congrFun hv (row r)).trans (Tread r)
#print axioms literal_option_columns_onto2039
end RectangularH3.FAOriginalQR2039
