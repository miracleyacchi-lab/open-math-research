import GridBase
import CellSparse
namespace Friedland.Word.Multiplication.Sparse
open Matrix Direct
open ResearchVerification.Friedland.SquareH2
open ResearchVerification.Friedland.SquareH2.DistinguishedGrid
set_option maxHeartbeats 3000000
variable {K : Type} [Fintype K] {n a d g : ℕ}

theorem lift_right (A : Matrix (Fin n) K ℕ) (X : Matrix K (Fin n) ℕ)
    (h : A.map (Nat.castRingHom F) * X.map (Nat.castRingHom F) = 1) :
    Function.Surjective (A.map (Nat.castRingHom ℂ)).mulVec := by
  let : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
  let T := (A*X).map (Nat.castRingHom ℤ)
  have hm : T.map (Int.castRingHom F) = 1 := by
    have aux : T.map (Int.castRingHom F) = (A*X).map (Nat.castRingHom F) := by
      ext i j
      change (((A*X) i j : ℤ) : F) = ((A*X) i j : F)
      simp
    rw [aux,Matrix.map_mul,h]
  have hd : T.det ≠ 0 := by
    intro ht
    have h' := congrArg Matrix.det hm
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,ht,map_zero,Matrix.det_one] at h'
    exact zero_ne_one h'
  have hu : IsUnit (T.map (Int.castRingHom ℂ)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    change (T.det : ℂ) ≠ 0
    exact_mod_cast hd
  have hc : T.map (Int.castRingHom ℂ) = (A*X).map (Nat.castRingHom ℂ) := by
    ext i j
    change (((A*X) i j : ℤ) : ℂ) = ((A*X) i j : ℂ)
    simp
  rw [hc,Matrix.map_mul] at hu
  intro y
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu y
  exact ⟨(X.map (Nat.castRingHom ℂ)).mulVec v,(Matrix.mulVec_mulVec _ _ _).trans hv⟩

theorem cell_witness (o : Fin g) (D : Data) (e : Fin n ≃ Row a d)
    (hn : Fintype.card (Col a d g)≤2048)
    (hc : ∀ i : Fin a,D.xr o i=D.xc o i)
    (h : ∀ q : Row a d,valid D n o g q.1 q.2.1 q.2.2 (e.symm q)=true) :
    Witness (A:=Fin a) (B:=Fin d) o := by
  let X : Matrix (Col a d g) (Fin n) ℕ := fun k j => digit (clip n (answer D k)) j.val
  have hs := lift_right ((coeff o D).submatrix e id) X (product o D e hn h)
  let xr : Fin g → Fin a → ℂ := fun t i => D.xr t i
  let xc : Fin g → Fin a → ℂ := fun t i => D.xc t i
  let y : Fin g → Fin d → ℂ := fun t i => D.y t i
  let z : Fin g → Fin d → ℂ := fun t i => D.z t i
  refine ⟨xr,xc,y,z,?_,?_⟩
  · funext i
    simp only [xr,xc,hc]
  have he (q : Row a d) (c : Col a d g) :
      cellMatrix o xr xc y z q c = (Nat.castRingHom ℂ) (coeff o D q c) := by
    change cellMatrix o xr xc y z q c = (coeff o D q c : ℂ)
    rcases c with i|⟨t,j⟩|⟨t,k⟩
    · by_cases h : i=q.1 <;> simp [cellMatrix,coeff,MiniCell.cellMatrix,y,z,h]
    · by_cases h : j=q.2.1 <;> simp [cellMatrix,coeff,MiniCell.cellMatrix,xc,z,h]
    · by_cases h : k=q.2.2 <;> simp [cellMatrix,coeff,MiniCell.cellMatrix,xr,y,h]
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (e i))
  refine ⟨v,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := e.surjective q
  have hq := congrFun hv i
  simpa only [Matrix.mulVec,dotProduct,he,Matrix.map_apply,Matrix.submatrix_apply,id_eq] using hq
#print axioms lift_right
#print axioms cell_witness
end Friedland.Word.Multiplication.Sparse
