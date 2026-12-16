import PacketBinBlocks
import PacketBinLimit

/-!
# Simultaneous lift of arbitrary prescribed bin polynomials

One common Y and one common parameter η realize all tests. The omitted
positions of a row are encoded by the inactive flag, not by silently
discarding a row of a shared column.
-/
namespace RectangularH3.Packet.Bin
open Filter Topology

noncomputable section
variable {m n : ℕ} {t : Fin m → ℂ} (L : Layout m n) (M : Markers t)

theorem test_sum (j : Fin n) (i : Fin m) (η : ℂ) (C : Fin n → Fin m → ℂ) :
    test L M j i (fun l => ∑ h, η^L.p h * C h l) =
      ∑ h, η^L.p h * test L M j i (C h) := by
  by_cases hj : j=L.ord
  · simp only [test,if_pos hj]
  simp only [test,if_neg hj,Markers.read,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro l _
  ac_rfl

def column (active : Fin n → Prop) [DecidablePred active] (x : Fin n → ℕ)
    (η : ℂ) (i : Fin m) : ℂ :=
  ∑ j, η^L.p j * (if active j then block L M j (x j) i else 0)

theorem column_limit (active : Fin n → Prop) [DecidablePred active]
    (x : Fin n → ℕ) (hx : ∀ j, active j → x j < L.w j)
    (ht : ∀ i, t i ≠ 0) (j : Fin n) (i : Fin m) :
    Tendsto (fun η : ℂ =>
      (t i ^ L.shift j)⁻¹ * ((η^L.p j)⁻¹ * test L M j i (column L M active x η)))
      (𝓝[≠] 0) (𝓝 (if active j then t i ^ x j else 0)) := by
  let C : Fin n → Fin m → ℂ := fun h l => if active h then block L M h (x h) l else 0
  have hc (h : Fin n) (hh : active h) : C h = block L M h (x h) := by
    funext l; simp only [C,if_pos hh]
  have hz (h : Fin n) (hh : ¬active h) : test L M j i (C h) = 0 := by
    simp [test,Markers.read,C,hh]
  have hp := weighted_limit L.p L.p_inj (fun h => test L M j i (C h)) j (by
    intro h hle
    by_cases hh : active h
    · rw [hc _ hh]
      exact block_earlier L M j h hle _ (hx _ hh) i
    exact hz _ hh)
  have eq : (t i ^ L.shift j)⁻¹ * test L M j i (C j) =
      (if active j then t i ^ x j else 0) := by
    by_cases hh : active j
    · rw [hc _ hh,block_self _ _ _ _ (hx _ hh),inv_mul_cancel_left₀
        (pow_ne_zero _ (ht i)),if_pos hh]
    rw [hz _ hh,mul_zero,if_neg hh]
  rw [← eq]
  change Tendsto (fun η : ℂ => (t i ^ L.shift j)⁻¹ *
    ((η^L.p j)⁻¹ * test L M j i (fun l => ∑ h, η^L.p h * C h l))) _ _
  simp_rw [test_sum]
  exact tendsto_const_nhds.mul hp

end
#print axioms column_limit
end RectangularH3.Packet.Bin
