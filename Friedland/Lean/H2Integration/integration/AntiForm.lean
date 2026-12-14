import QuotientBlocks
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open Matrix WeightedMoments ActualSupportRank OrderedPathWitness Chain CanonicalMatrix
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
variable {d a g b e:ℕ}
local notation "S" => OrderedPathWitness.balanced d a g
local notation "T" => OrderedPathWitness.balanced d b e

theorem anti_entry (Z:Matrix (Fin a) (Fin e) ℂ) (i:Fin a) (j:Fin e)
    (k l:Fin (d+1)) :
    (embed d g b Z).val (longIn d i k) (shortOut d j l) =
      if k=l.rev then (-1:ℂ)^l.val * Z i j else 0 := by
  change PathPencil.lift d (d+1) (fun _ => Z i j) l.val k.val=_
  unfold PathPencil.lift PathPencil.paddedParameter
  have he:d≤l.val+k.val ∧ l.val+k.val<d+1 ↔ k=l.rev := by
    rw [Fin.ext_iff,Fin.val_rev]
    omega
  rw [if_pos (show l.val≤d by omega)]
  by_cases h:k=l.rev
  · rw [dif_pos (he.mpr h),if_pos h]
  · rw [dif_neg (mt he.mp h),if_neg h,mul_zero]

theorem anti_left (Z:Matrix (Fin a) (Fin e) ℂ) (L:Matrix (Output S) (Input S) ℂ)
    (o:Output S) (j:Fin e) (l:Fin (d+1)) :
    (L*(embed d g b Z).val) o (shortOut d j l) =
      ∑ i:Fin a, L o (longIn d i l.rev) * ((-1:ℂ)^l.val * Z i j) := by
  rw [Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ i:Fin a, ∑ k:Fin (d+1), L o (longIn d i k) *
    (embed d g b Z).val (longIn d i k) (shortOut d j l)) +
    (∑ i:Fin g, ∑ k:Fin d, L o ⟨.inr i,k⟩ * 0) = _
  simp [anti_entry]

theorem anti_product (Z:Matrix (Fin a) (Fin e) ℂ) (L:Matrix (Output S) (Input S) ℂ)
    (R:Matrix (Output T) (Input T) ℂ) (o:Output S) (u:Input T) :
    (L*(embed d g b Z).val*R) o u =
      ∑ j:Fin e, ∑ l:Fin (d+1), (∑ i:Fin a,
        L o (longIn d i l.rev) * ((-1:ℂ)^l.val * Z i j)) * R (shortOut d j l) u := by
  rw [Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_sum_type]
  have hz (i:Fin b) (k:Fin (d+2)) :
      (L*(embed d g b Z).val) o ⟨.inl i,k⟩=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨m,t⟩ _
    rcases m with m|m <;> exact mul_zero _
  change (∑ i:Fin b, ∑ k:Fin (d+2), (L*(embed d g b Z).val) o ⟨.inl i,k⟩ *
    R ⟨.inl i,k⟩ u) +
    (∑ j:Fin e, ∑ l:Fin (d+1), (L*(embed d g b Z).val) o (shortOut d j l) *
      R (shortOut d j l) u) = _
  simp only [hz,zero_mul,Finset.sum_const_zero,zero_add,anti_left]

theorem detect_sum (M : Matrix (Output S) (Input T) ℂ) (o:Fin g) (u:Fin b) :
    detect d a g b e M (o,u) =
      ∑ k:Fin (d+1), (-1:ℂ)^k.val * M (shortOut d o k.rev) (longIn d u k) := by
  change projectAt d (zeroOut (fun x : Out (d+1) d => M (shortOut d o x.2) (longIn d u x.1)))=_
  rw [projectAt,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [zeroOut,dif_pos k.isLt,dif_pos (Nat.sub_le d k.val)]
  have he : (⟨d-k.val,by omega⟩ : Fin (d+1)) = k.rev := Fin.ext (by rw [Fin.val_rev];simp)
  rw [he]
#print axioms anti_product
#print axioms detect_sum
end
end ResearchVerification.Friedland.RectH2.CommonFloor
