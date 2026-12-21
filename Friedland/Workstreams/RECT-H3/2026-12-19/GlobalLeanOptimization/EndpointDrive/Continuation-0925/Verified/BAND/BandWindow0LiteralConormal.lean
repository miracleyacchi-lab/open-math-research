import BandWindow0Incoming
import BandLiteralWindowProduct

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def win0EarlySlice : Fin 3 ↪ Fin 95 := Fin.castLEEmb (by decide)

private theorem win0_sum_first_three (f : Fin 95 → ZMod 1009) :
    (∑ k : Fin 95, if k.val < 3 then f k else 0) =
      ∑ s : Fin 3, f (win0EarlySlice s) := by
  have he : ∀ k : Fin 95, k ∈ Finset.univ.map win0EarlySlice ↔ k.val<3 := by
    intro k
    constructor
    · intro h
      obtain ⟨s,_,hs⟩ := Finset.mem_map.mp h
      have hval : s.val=k.val := congrArg Fin.val hs
      have := s.isLt
      omega
    · intro h
      exact Finset.mem_map.mpr ⟨⟨k.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
  calc
    _ = ∑ k ∈ Finset.univ.map win0EarlySlice, if k.val<3 then f k else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      exact if_neg (fun h => hk ((he k).mpr h))
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro s _
      have h : (win0EarlySlice s).val<3 := s.isLt
      simp [h]

private theorem win0_select_rows_of_zero
    {K I J L : Type} [Semiring K] [Fintype J]
    (A : Matrix I J K) (f : L → I) (v : J → K)
    (h : A.mulVec v=0) : (A.submatrix f id).mulVec v=0 := by
  funext i
  exact congrFun h (f i)

private theorem win0_mul_assoc_select
    {K I J P F R : Type} [Semiring K] [Fintype J] [Fintype P] [Fintype F]
    (A : Matrix I J K) (B : Matrix J P K) (C : Matrix P F K)
    (f : R → I) (v : F → K) (h : (A*(B*C)).mulVec v=0) :
    ((A*B*C).submatrix f id).mulVec v=0 :=
  win0_select_rows_of_zero (A*B*C) f v
    ((congrArg (fun D : Matrix I F K => D.mulVec v) (Matrix.mul_assoc A B C)).trans h)

/-- Actual homogeneous conormal reaches the first window equation in the
same archived slice coordinates. The slice premises identify the actual
slices as Npair*K, not only their dimensions. -/
theorem win0_actual_residual_zero
    (u : TensorIndex 13 13 95 → ZMod 1009)
    (hu : ((tangentMatrix pilot1395.coordX pilot1395.coordY pilot1395.coordZ)ᵀ).mulVec u=0)
    (d : Fin 3 → Fin 10 → ZMod 1009)
    (hSlice : ∀ s : Fin 3,
      (pairPilotN*(win0K s)).mulVec (d s) = fun p =>
        u (p.1,p.2,win0EarlySlice s)) :
    (win0Physical win0K).mulVec (win0Incoming d)=0 := by
  let W := pairPilotN*win0WeightBlock win0K
  have hW : W.mulVec (win0Incoming d) = fun p => ∑ k : Fin 95,
      (if pilot1395.winStart 0 ≤ k.val ∧ k.val<pilot1395.winEnd 0 then
        (pilot1395.bandWeight 0 k.val : ZMod 1009) else 0) * u (p.1,p.2,k) := by
    funext p
    rw [show W = _ from rfl,win0_incoming_physical_explicit]
    have hStart : pilot1395.winStart 0=0 := rfl
    have hEnd : pilot1395.winEnd 0=3 := rfl
    simp only [hStart,hEnd,Nat.zero_le,true_and,ite_mul,zero_mul]
    rw [win0_sum_first_three]
    apply Finset.sum_congr rfl
    intro s _
    rw [hSlice s]
    rfl
  have hEq := literal_window_product_zero pilot1395 0 (by decide) (by decide)
    u hu W (win0Incoming d) hW
  exact win0_mul_assoc_select
    (retainedArmRows (pilot1395.coordX (95:Fin 135)) (pilot1395.coordY (95:Fin 135)))
    pairPilotN (win0WeightBlock win0K) win0ArmIndex (win0Incoming d) hEq

#print axioms win0_actual_residual_zero
end RectangularH3.LowDeficit.BAND
