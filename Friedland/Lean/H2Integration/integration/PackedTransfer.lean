import GridBase
import Solver1009
namespace ResearchVerification.Friedland.SquareH2.PackedTransfer
open Matrix
open _root_.Friedland.Word.Multiplication

def check {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  Solver.confirm (A.map (Int.castRingHom (ZMod 1009)))

theorem unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hn : n≤2048)
    (h : check A=true) : IsUnit (A.map (Int.castRingHom ℂ)) := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  have hm := Solver.checked (A.map (Int.castRingHom (ZMod 1009))) hn h
  have hdet : (A.map (Int.castRingHom (ZMod 1009))).det ≠ 0 :=
    det_ne_zero_of_right_inverse hm
  have hA : A.det ≠ 0 := by
    intro he
    apply hdet
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,he,map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change (A.det : ℂ) ≠ 0
  exact_mod_cast hA

theorem surjective {Q D : Type} [Fintype D] [DecidableEq D]
    {n : ℕ} (M : Matrix Q D ℂ) (A : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin n ≃ Q) (c : Fin n → D)
    (he : ∀ i j,M (e i) (c j)=(A i j:ℂ))
    (hn : n≤2048) (h : check A=true) : Function.Surjective M.mulVec := by
  classical
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr (unit A hn h)
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (e i))
  refine ⟨fun d => ∑ j : Fin n,if c j=d then v j else 0,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := e.surjective q
  rw [TensorBorderGlue.mulVec_column_extension]
  simp_rw [he]
  exact congrFun hv i
#print axioms unit
#print axioms surjective
end ResearchVerification.Friedland.SquareH2.PackedTransfer
