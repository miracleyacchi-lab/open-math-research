import ThirdG8PhysicalRankGrowth2320
import ThirdG7RankPath1759

namespace RectangularH3.ThirdG9
open Matrix Module
variable {K I J P B : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P] [DecidableEq P] {s : ℕ}

def g8BlockMask2342 (part : ℕ → B) (sel : ℕ → Prop) (b : B) (i : Fin s) : Prop :=
  sel i.val ∧ part i.val = b

omit [Fintype P] [DecidableEq P] in
/-- The concrete masked prefix on the original labels is the full-roster
centre span at exactly the original cut j, with no duplicate labels. -/
theorem g8_front_range2342 (part : ℕ → B) (sel : ℕ → Prop) (j : Fin s)
    (u : Fin s → P → K) :
    let take : Fin (j.val+1) → Fin s := Fin.castLE (Nat.succ_le_of_lt j.isLt)
    let keep : Fin (j.val+1) → Prop := fun i => g8BlockMask2342 part sel (part j.val) (take i)
    letI : DecidablePred keep := fun _ => Classical.propDecidable _
    let A := Matrix.of (fun (i : P) (k : EarlierChosen keep (Fin.last j.val)) => u (take k.val) i)
    LinearMap.range A.mulVecLin = g7OriginalCentreSpan (K := K)
      (g8BlockMask2342 part sel (part j.val)) u j.val := by
  classical
  let take : Fin (j.val+1) → Fin s := Fin.castLE (Nat.succ_le_of_lt j.isLt)
  let keep : Fin (j.val+1) → Prop := fun i => g8BlockMask2342 part sel (part j.val) (take i)
  let A := Matrix.of (fun (i : P) (k : EarlierChosen keep (Fin.last j.val)) => u (take k.val) i)
  change LinearMap.range A.mulVecLin = _
  rw [Matrix.range_mulVecLin,g7OriginalCentreSpan]
  congr 1
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨Fin.castLE (Nat.succ_le_of_lt j.isLt) i.val,i.property.1,i.property.2⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨⟨i.val.val,Nat.lt_succ_of_lt i.property.1⟩,i.property.1,i.property.2⟩,rfl⟩

noncomputable def g8ActualPrefixRank2342 (part : ℕ → B) (sel : ℕ → Prop)
    (u v : Fin s → P → K) (j : Fin s) : ℕ :=
  finrank K (g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) u j.val) +
  finrank K (g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) v j.val)

noncomputable def g8ActualGain2342 (part : ℕ → B) (sel : ℕ → Prop)
    (u v : Fin s → P → K) (j : Fin s) : ℕ := by
  classical
  exact (if u j ∈ g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) u j.val then 0 else 1) +
    (if v j ∈ g7OriginalCentreSpan (K := K) (g8BlockMask2342 part sel (part j.val)) v j.val then 0 else 1)

#print axioms g8_front_range2342
end RectangularH3.ThirdG9
