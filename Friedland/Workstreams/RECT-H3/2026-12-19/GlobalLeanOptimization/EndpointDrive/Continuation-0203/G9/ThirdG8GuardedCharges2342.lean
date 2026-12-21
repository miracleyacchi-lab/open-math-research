import ThirdG8GuardedLedger2342
import ThirdG8ActualPrefixSpan2342

namespace RectangularH3.ThirdG9
open Matrix Module
variable {K I J P B : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] {s : ℕ}

noncomputable def g8PhysicalCharge2342 (rank old gain : ℕ) : ℕ :=
  if gain = 0 then 2*rank-old else if gain = 1 then rank else old+1

/-- The guarded ledger's losses are exactly the physical branch charges,
using the two full old centre spans rather than only their chosen sublists. -/
theorem g8_guarded_ledger_charge2342
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (part : ℕ → B) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (cost : Fin s → ℕ) (h : G8GuardedLedger2342 M row col part sel X Y cost)
    (j : Fin s) :
    let u := fun j => donorFirstCoords M col (X j)
    let v := fun j => donorSecondCoords M row col (Y j)
    cost j = g8PhysicalCharge2342 (Fintype.card P)
      (g8ActualPrefixRank2342 part sel u v j) (g8ActualGain2342 part sel u v j) := by
  classical
  dsimp only
  let u := fun j => donorFirstCoords M col (X j)
  let v := fun j => donorSecondCoords M row col (Y j)
  let take : Fin (j.val+1) → Fin s := Fin.castLE (Nat.succ_le_of_lt j.isLt)
  let k := Fin.last j.val
  let keep : Fin (j.val+1) → Prop := fun i => sel i.val ∧ part i.val = part j.val
  let L := g7PrefixL M col keep (X ∘ take) k
  let R := g7PrefixR M row col keep (Y ∘ take) k
  obtain ⟨tag,hcost,hTag,hPivot⟩ := h j
  have hRead (f : Fin s → P → K) :
      LinearMap.range (Matrix.of (fun (i : P) (k' : EarlierChosen keep k) =>
        f (take k'.val) i)).mulVecLin =
        g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) f j.val := by
    let F := Matrix.of (fun (i : P) (k' : EarlierChosen keep k) => f (take k'.val) i)
    change LinearMap.range F.mulVecLin = _
    rw [Matrix.range_mulVecLin,g7OriginalCentreSpan]
    congr 1
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨⟨take a.val,a.property.1,a.property.2⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨⟨⟨a.val.val,Nat.lt_succ_of_lt a.property.1⟩,a.property.1,a.property.2⟩,rfl⟩
  have hOldL : LinearMap.range L.mulVecLin =
    g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) u j.val := hRead u
  have hOldR : LinearMap.range Rᵀ.mulVecLin =
    g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) v j.val := hRead v
  have hpq : g8ActualPrefixRank2342 part sel u v j = tag.1.1.val + tag.1.2.1.val := by
    change finrank K (g7OriginalCentreSpan (g8BlockMask2342 part sel (part j.val)) u j.val) +
      finrank K (g7OriginalCentreSpan (g8BlockMask2342 part sel (part j.val)) v j.val) = _
    rw [← hOldL,← hOldR]
    change L.rank + Rᵀ.rank = _
    rw [Matrix.rank_transpose,← hTag.1,← hTag.2.1]
  have hg := g8_occupied_stratum_is_original_growth M row col (X ∘ take) (Y ∘ take)
    keep tag hTag hPivot.1 hPivot.2
  have hj : take (Fin.last j.val) = j := Fin.ext rfl
  simp only [Function.comp_apply,hj] at hg
  have hLeft : LinearMap.range (g7PrefixL M col keep (X ∘ take) (Fin.last j.val)).mulVecLin =
      g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) u j.val := hOldL
  have hRight : LinearMap.range (g7PrefixR M row col keep (Y ∘ take) (Fin.last j.val))ᵀ.mulVecLin =
      g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) v j.val := hOldR
  rw [hLeft,hRight] at hg
  change cost j = g8PhysicalCharge2342 _ (g8ActualPrefixRank2342 part sel u v j)
    (g8ActualGain2342 part sel u v j)
  rw [hcost,hpq]
  let A := g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) u j.val
  let B := g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) v j.val
  have hG : g8ActualGain2342 part sel u v j =
      (if u j ∈ A then 0 else 1) + if v j ∈ B then 0 else 1 := rfl
  rw [hG]
  rcases hcase : tag.2 with a | (b | (c | d))
  · rw [hcase] at hg
    change u j ∈ A ∧ v j ∈ B at hg
    simp [g7_literal_branch_loss,hcase,g8PhysicalCharge2342,hg.1,hg.2,Nat.sub_sub]
  · rw [hcase] at hg
    change u j ∉ A ∧ v j ∈ B at hg
    simp [g7_literal_branch_loss,hcase,g8PhysicalCharge2342,hg.1,hg.2]
  · rw [hcase] at hg
    change u j ∈ A ∧ v j ∉ B at hg
    simp [g7_literal_branch_loss,hcase,g8PhysicalCharge2342,hg.1,hg.2]
  · rw [hcase] at hg
    change u j ∉ A ∧ v j ∉ B at hg
    simp [g7_literal_branch_loss,hcase,g8PhysicalCharge2342,hg.1,hg.2]

#print axioms g8_guarded_ledger_charge2342
end RectangularH3.ThirdG9
