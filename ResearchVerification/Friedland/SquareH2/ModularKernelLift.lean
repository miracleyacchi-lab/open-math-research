import ResearchVerification.Friedland.GenericSquareGrowth
import ResearchVerification.Friedland.SquareH2.CompactElimination1009

/-! Lift an exact modular zero-kernel test on the actual transposed
integer tangent to the characteristic-zero spanning statement. -/
namespace ResearchVerification.Friedland.SquareH2.ModularKernelLift

open Matrix GroupedCollisionGlue
open scoped BigOperators

theorem surjective {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (A : Matrix D Q ℤ)
    (hk : ∀ v : Q → ZMod 1009,
      (A.map (Int.castRingHom (ZMod 1009))).mulVec v=0 → v=0) :
    Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let M : Matrix Q D (ZMod 1009) := A.transpose.map (Int.castRingHom (ZMod 1009))
  have hind : LinearIndependent (ZMod 1009) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hh : (A.map (Int.castRingHom (ZMod 1009))).mulVec f=0 := by
      funext d
      simpa [M,Matrix.row,Matrix.mulVec,dotProduct,Matrix.map_apply,
        Matrix.transpose_apply,mul_comm] using congrFun hf d
    exact congrFun (hk f hh) q
  have hdim : Module.finrank (ZMod 1009) (LinearMap.range M.mulVecLin) =
      Module.finrank (ZMod 1009) (Q → ZMod 1009) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  have hs : Function.Surjective M.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  choose v hv using fun q : Q => hs (fun i => if i=q then 1 else 0)
  let B : Matrix D Q ℤ := fun d q => (v q d).val
  have hB (d : D) (q : Q) : (B.map (Int.castRingHom (ZMod 1009))) d q=v q d := by
    change (((v q d).val : ℤ) : ZMod 1009)=v q d
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  apply modular_right_inverse_lift 1009 A.transpose B
  ext i j
  simp only [Matrix.mul_apply,hB]
  have H := congrFun (hv j) i
  simpa [M,Matrix.mulVec,dotProduct,Matrix.one_apply] using H

theorem transport {Q D I J : Type} [Fintype D] [Fintype J]
    (M : Matrix I J ℂ) (A : Matrix D Q ℤ)
    (e : Q ≃ I) (c : D ≃ J)
    (he : ∀ i j,M (e i) (c j)=(A j i:ℂ))
    (hs : Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec) :
    Function.Surjective M.mulVec := by
  intro T
  obtain ⟨v,hv⟩ := hs (fun q => T (e q))
  refine ⟨fun j => v (c.symm j),?_⟩
  funext i
  obtain ⟨q,rfl⟩ := e.surjective i
  change (∑ j,M (e q) j*v (c.symm j))=T (e q)
  rw [← c.sum_comp (fun j => M (e q) j*v (c.symm j))]
  simp only [Equiv.symm_apply_apply,he]
  exact congrFun hv q

#print axioms surjective
#print axioms transport

end ResearchVerification.Friedland.SquareH2.ModularKernelLift
