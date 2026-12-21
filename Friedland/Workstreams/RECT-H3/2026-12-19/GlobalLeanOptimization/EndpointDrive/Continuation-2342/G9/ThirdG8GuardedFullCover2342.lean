import ThirdG8GuardedLedger2342

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
universe wI wJ
variable {K : Type*} {I : Type wI} {J : Type wJ} [Field K] [Fintype I] [Fintype J]

/-- With the actual block-local donor pivots, the finite rational
cover carries an exact ledger of the occupied strata. Each label's
raw slot loss is charged once; the chart's parameter count plus the
sum of these losses is exactly projective rank dimension plus the raw
ambient dimension. A strict G8 inequality is not inferred from this identity. -/
theorem g8_all_block_labels_guarded2342 {B : Type*} (r : ℕ) (hr : 0<r) (s : ℕ)
    (part : ℕ → B) (sel : ℕ → Prop) :
    ∃ (T : Type (max wI wJ)) (_ : Fintype T) (F : T → G7RankedPathChart K I J r s),
      ∀ (M : Matrix I J K) (X : Fin s → I → K) (Y : Fin s → J → K),
        M.rank = r → G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y →
        ∃ (t : T) (a : K), a ≠ 0 ∧ G7OriginalPathRead (F t).raw (a • M) X Y ∧
          ∃ cost : Fin s → ℕ,
            G8GuardedLedger2342 (a • M) (F t).row (F t).col part sel X Y cost ∧
            (F t).raw.m + (∑ j, cost j) =
              (r * (Fintype.card I + Fintype.card J - r) - 1) +
                s * (Fintype.card I + Fintype.card J) := by
  classical
  induction s with
  | zero =>
    obtain ⟨d,N,hU,hCover⟩ := g7_finite_projective_rank_start (K := K) (I := I) (J := J) r hr
    let F (c : G7RankStartCode I J r) : G7RankedPathChart K I J r 0 :=
      ⟨⟨_,d c,N c,Fin.elim0,Fin.elim0⟩,c.row,c.col,hU c⟩
    refine ⟨G7RankStartCode I J r,inferInstance,F,?_⟩
    intro M X Y hM _ _
    obtain ⟨c,z,hn,hz,hEq⟩ := hCover M hM
    refine ⟨c,_,inv_ne_zero hn,?_,Fin.elim0,?_,?_⟩
    · refine ⟨z,hz,hEq,?_,?_⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · change (r * (Fintype.card I + Fintype.card J - r) - 1) +
          (∑ i : Fin 0, (Fin.elim0 i : ℕ)) =
        (r * (Fintype.card I + Fintype.card J - r) - 1) +
          0 * (Fintype.card I + Fintype.card J)
      simp
  | succ s ih =>
    obtain ⟨T,hT,F,hF⟩ := ih
    let sel' : Fin (s+1) → Prop := fun i => sel i.val ∧ part i.val = part s
    have hNext (c : T) :=
      g8_actual_next_masked_pivots2342 (F c).raw (F c).row (F c).col (F c).hp sel'
    choose H hH tag Leg hBudget hGo using hNext
    let TT := Σ c : T, H c
    let hTT : Fintype TT := @Sigma.instFintype T H hH hT
    let FF (c : TT) : G7RankedPathChart K I J r (s+1) :=
      (F c.1).extend (Leg c.1 c.2)
    refine ⟨TT,hTT,FF,?_⟩
    intro M X Y hM hd hs
    let X₀ : Fin s → I → K := X ∘ Fin.castSucc
    let Y₀ : Fin s → J → K := Y ∘ Fin.castSucc
    have hD : G7OriginalDiagonal M X₀ Y₀ := fun i => hd i.castSucc
    have hS : G7OriginalBlockStar M part sel X₀ Y₀ := by
      intro i j hij h he
      exact hs i.castSucc j.castSucc hij h he
    obtain ⟨c,a,ha,read,oldCost,hOccupied,hCount⟩ := hF M X₀ Y₀ hM hD hS
    obtain ⟨z,hz,he,hX,hY⟩ := read
    have haM : (a • M).rank = Fintype.card (Fin r) := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero ha),hM,Fintype.card_fin]
    have haD (i : Fin (s+1)) : dotProduct (X i) ((a • M) *ᵥ Y i) = 0 := by
      rw [Matrix.smul_mulVec,dotProduct_smul,hd i,smul_zero]
    have haS (i j : Fin (s+1)) (hij : i<j) (h : sel' i)
        (hj : sel' j ∨ j = Fin.last s) :
        dotProduct (X i) ((a • M) *ᵥ Y j) = 0 ∧
        dotProduct (X j) ((a • M) *ᵥ Y i) = 0 := by
      have hpart : part i.val = part j.val := by
        rcases hj with h' | rfl
        · exact h.2.trans h'.2.symm
        · exact h.2
      obtain ⟨h1,h2⟩ := hs i j hij h.1 hpart
      constructor
      · rw [Matrix.smul_mulVec,dotProduct_smul,h1,smul_zero]
      · rw [Matrix.smul_mulVec,dotProduct_smul,h2,smul_zero]
    obtain ⟨k,hTag,hPivot,readK⟩ := hGo c (a • M) X Y z hz he hX hY haM haD haS
    obtain ⟨t,ht,hx,hy,hg⟩ := readK
    let lastCost := g7_literal_branch_loss (tag c k)
    let cost : Fin (s+1) → ℕ := Fin.lastCases lastCost oldCost
    refine ⟨⟨c,k⟩,a,ha,?_,cost,?_,?_⟩
    · refine ⟨t,ht,?_⟩
      exact g7_raw_path_extend_readback (F c).raw (Leg c k).D (Leg c k).G
        (Leg c k).X (Leg c k).Y z hz t ht (a • M) X Y he hX hY hg hx hy
    · exact g8_guarded_ledger_extend2342 (a • M) (F c).row (F c).col
        part sel X Y oldCost lastCost hOccupied ⟨tag c k,rfl,hTag,hPivot⟩
    · have hI : r ≤ Fintype.card I := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (F c).row (F c).row.injective
      have hJ : r ≤ Fintype.card J := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (F c).col (F c).col.injective
      have hLoss := g7_raw_slots_plus_branch_loss (F c).raw.m (Fintype.card I) (Fintype.card J)
        (by simpa only [Fintype.card_fin] using hI) (by simpa only [Fintype.card_fin] using hJ)
        (tag c k)
      rw [← hBudget c k] at hLoss
      change (Leg c k).m + (∑ j, cost j) =
        r * (Fintype.card I + Fintype.card J - r) - 1 +
          (s+1) * (Fintype.card I + Fintype.card J)
      rw [Fin.sum_univ_castSucc, Nat.succ_mul]
      simp only [cost,Fin.lastCases_castSucc,Fin.lastCases_last]
      change (Leg c k).m + ((∑ i, oldCost i) + g7_literal_branch_loss (tag c k)) = _
      omega

#print axioms g8_all_block_labels_guarded2342
end RectangularH3.ThirdG9
