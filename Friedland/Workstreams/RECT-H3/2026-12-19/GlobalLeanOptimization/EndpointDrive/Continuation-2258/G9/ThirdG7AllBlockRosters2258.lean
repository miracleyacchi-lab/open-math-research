import ThirdG7MaskedActualNext2258
import ThirdG7AllOriginalRosters2232

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
universe wI wJ
variable {K : Type*} {I : Type wI} {J : Type wJ} [Field K] [Fintype I] [Fintype J]

def G7OriginalBlockStar {B : Type*} {s : ℕ}
    (M : Matrix I J K) (part : ℕ → B) (sel : ℕ → Prop)
    (X : Fin s → I → K) (Y : Fin s → J → K) : Prop :=
  ∀ i j, i < j → sel i.val → part i.val = part j.val →
    dotProduct (X i) (M *ᵥ Y j) = 0 ∧ dotProduct (X j) (M *ᵥ Y i) = 0

/-- Finite rational coverage for the original diagonal/star ordered
roster with separate donor blocks, on every positive-rank projective form of a fixed rank. The
coefficients of each leaf and its domain are fixed before any roster.
This is a coverage statement; the G8 slot inequality is a separate input
to the projection theorem. -/
theorem g7_all_block_labels_fixed_rank {B : Type*} (r : ℕ) (hr : 0<r) (s : ℕ)
    (part : ℕ → B) (sel : ℕ → Prop) :
    ∃ (T : Type (max wI wJ)) (_ : Fintype T) (F : T → G7RankedPathChart K I J r s),
      ∀ (M : Matrix I J K) (X : Fin s → I → K) (Y : Fin s → J → K),
        M.rank = r → G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y →
        ∃ (t : T) (a : K), a ≠ 0 ∧ G7OriginalPathRead (F t).raw (a • M) X Y := by
  classical
  induction s with
  | zero =>
    obtain ⟨d,N,hU,hCover⟩ := g7_finite_projective_rank_start (K := K) (I := I) (J := J) r hr
    let F (c : G7RankStartCode I J r) : G7RankedPathChart K I J r 0 :=
      ⟨⟨_,d c,N c,Fin.elim0,Fin.elim0⟩,c.row,c.col,hU c⟩
    refine ⟨G7RankStartCode I J r,inferInstance,F,?_⟩
    intro M X Y hM _ _
    obtain ⟨c,z,hn,hz,hEq⟩ := hCover M hM
    refine ⟨c,_,inv_ne_zero hn,z,hz,hEq,?_,?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ s ih =>
    obtain ⟨T,hT,F,hF⟩ := ih
    let sel' : Fin (s+1) → Prop := fun i => sel i.val ∧ part i.val = part s
    have hNext (c : T) :=
      g7_actual_next_masked_block_roster (F c).raw (F c).row (F c).col (F c).hp sel'
    choose H hH Leg hGo using hNext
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
    obtain ⟨c,a,ha,z,hz,he,hX,hY⟩ := hF M X₀ Y₀ hM hD hS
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
    obtain ⟨k,t,ht,hx,hy,hg⟩ :=
      hGo c (a • M) X Y z hz he hX hY haM haD haS
    refine ⟨⟨c,k⟩,a,ha,t,ht,?_⟩
    exact g7_raw_path_extend_readback (F c).raw (Leg c k).D (Leg c k).G
      (Leg c k).X (Leg c k).Y z hz t ht (a • M) X Y he hX hY hg hx hy

#print axioms g7_all_block_labels_fixed_rank
end RectangularH3.ThirdG9
