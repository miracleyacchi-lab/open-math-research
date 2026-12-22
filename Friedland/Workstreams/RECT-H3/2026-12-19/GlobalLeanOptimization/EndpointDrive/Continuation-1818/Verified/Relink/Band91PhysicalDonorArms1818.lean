import Band91PhysicalSliceArms1818

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem band91_weighted_reorder1818
    (x : Fin 13 → ZMod 1009) (N : Fin 13 → Fin 35 → ZMod 1009)
    (w : Fin 91 → ZMod 1009) (z : Fin 91 → Fin 35 → ZMod 1009) :
    (∑ v : Fin 35, (∑ i : Fin 13, x i * N i v) * (∑ k : Fin 91, w k * z k v)) =
      ∑ i : Fin 13, ∑ k : Fin 91, (x i * w k) * ∑ v : Fin 35, N i v * z k v := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i : Fin 13, ∑ v : Fin 35, ∑ k : Fin 91, (x i * N i v) * (w k * z k v) :=
      Finset.sum_comm
    _ = ∑ i : Fin 13, ∑ k : Fin 91, ∑ v : Fin 35, (x i * N i v) * (w k * z k v) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- Once each slice is read in the same radial frame, every original donor
arm is exactly an equation on its weighted slice coefficient sum. Uses the
actual third coordinates even outside the initial literal block. -/
theorem band91_actual_donor_arms1818
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0)
    (z : Fin 91 → Fin 35 → ZMod 1009)
    (hread : ∀ i j k, u (i,j,k) = ∑ v : Fin 35, (pairNat1818 i j v : ZMod 1009) * z k v)
    (t : Fin 134) :
    (band91ArmMatrix1818 t).mulVec (fun v => ∑ k : Fin 91, raw91seed1.coordZ t k * z k v) = 0 := by
  funext r
  change (∑ v : Fin 35, armPhysical1818 t r v * (∑ k : Fin 91, raw91seed1.coordZ t k * z k v)) = 0
  by_cases hr : r.val < 12
  · let i : Fin 13 := ⟨r.val+1,by omega⟩
    have he (v : Fin 35) : armPhysical1818 t r v =
        ∑ j : Fin 13, raw91seed1.coordY t j * (pairNat1818 i j v : ZMod 1009) := by
      simp only [armPhysical1818,hr,dite_true,i]
    have hh := congrFun h (t,.inl i)
    rw [literal_first_arm raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ u t i] at hh
    simp only [Pi.zero_apply] at hh
    simp only [he]
    exact (band91_weighted_reorder1818 (fun j => raw91seed1.coordY t j)
      (fun j v => (pairNat1818 i j v : ZMod 1009)) (fun k => raw91seed1.coordZ t k) z).trans
      ((Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ =>
          congrArg (fun w => (raw91seed1.coordY t j * raw91seed1.coordZ t k) * w)
            (hread i j k).symm))).trans hh)
  · let j : Fin 13 := ⟨r.val-11,by have := r.isLt; omega⟩
    have he (v : Fin 35) : armPhysical1818 t r v =
        ∑ i : Fin 13, raw91seed1.coordX t i * (pairNat1818 i j v : ZMod 1009) := by
      simp only [armPhysical1818,hr,dite_false,j]
    have hh := congrFun h (t,.inr (.inl j))
    rw [literal_second_arm raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ u t j] at hh
    simp only [Pi.zero_apply] at hh
    simp only [he]
    exact (band91_weighted_reorder1818 (fun i => raw91seed1.coordX t i)
      (fun i v => (pairNat1818 i j v : ZMod 1009)) (fun k => raw91seed1.coordZ t k) z).trans
      ((Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun k _ =>
          congrArg (fun w => (raw91seed1.coordX t i * raw91seed1.coordZ t k) * w)
            (hread i j k).symm))).trans hh)

#print axioms band91_actual_donor_arms1818
end RectangularH3.LowDeficit.BAND
