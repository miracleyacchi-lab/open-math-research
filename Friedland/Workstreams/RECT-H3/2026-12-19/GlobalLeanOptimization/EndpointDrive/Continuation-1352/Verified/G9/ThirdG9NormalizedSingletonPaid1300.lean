import ThirdG8ActualOrdinaryMass0203
import ThirdG9ActualSingletonMargin0203
import ThirdG9ActualFlatOccupied0245
import ThirdG9ActualNormalizedRank1034R4

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
noncomputable section

private theorem g9_bridge_edge_count1300 (xs : List Bool) :
    g8OriginalEdgeCount0134 xs = xs.length + 2*g8OneWayStarMass0203 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [g8OriginalEdgeCount0134,g8OneWayStarMass0203,List.length_cons,
      Bool.false_eq_true,if_false,if_true,ih] <;> omega

/-- A paid singleton conormal quotient from the actual retained, ordered
fibre ledger. Both orientations are allowed, since only the exact
arithmetic loss (not the physical guarded ledger) is swapped. -/
theorem g9_normalized_singleton_paid1300 {I J C : Type*}
    [Fintype I] [Fintype J] [Fintype C] {s : ℕ}
    (part : ℕ → C) (sel : ℕ → Prop) (t N D r : ℕ)
    (ht : 2≤t) (hR : 2≤r) (hRI : r≤Fintype.card I) (hRJ : r≤Fintype.card J)
    (hA : 2*t≤Fintype.card I) (hB : 2*t≤Fintype.card J)
    (hNs : s=N-3) (hN : 3≤N) (hD0 : 1≤D)
    (hArea : N+D=Fintype.card I*Fintype.card J)
    (hDemand : (D:ℤ)=(t-1:ℤ)*((Fintype.card I:ℤ)+Fintype.card J-t))
    (hWidth : ∀ b, (g8ActualFibreSelections0134 (s:=s) part sel b).length≤t)
    (hMass : 2*(∑ b, g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=s) part sel b))=D-1) :
    G9NormPay1034 (I:=I) (J:=J) (s:=s) part sel r := by
  classical
  intro M X Y V W hr hDiag hStar _ _ a ha row col cost hP hL
  have hmr : (a • M).rank = Fintype.card (Fin r) := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero ha),
      hr,Fintype.card_fin]
  have hd : G7OriginalDiagonal (a • M) X Y := by
    intro i
    rw [Matrix.smul_mulVec,dotProduct_smul,hDiag i,smul_zero]
  have hs : G7OriginalBlockStar (a • M) part sel X Y := by
    intro i j hij hi hp
    obtain ⟨hl,hr⟩ := hStar i j hij hi hp
    constructor <;> rw [Matrix.smul_mulVec,dotProduct_smul]
    · rw [hl,smul_zero]
    · rw [hr,smul_zero]
  have hBudget : (((r*(Fintype.card I+Fintype.card J-r)-1 : ℕ)):ℚ) <
      ((∑ j,cost j)+min 4 (r+1) : ℕ) := by
    let S := g8ActualFibreSelections0134 (s:=s) part sel
    let A := Fintype.card I
    let B := Fintype.card J
    by_cases hNF : r+2≤2*t
    · let σ : ℚ := ((g8RectangleCost2342 t r:ℚ)-t)/((t:ℚ)*((t:ℚ)-1))
      have hDP := g8_actual_guarded_cost_total0245 (a • M) row col hmr hP part sel X Y hd hs cost hL
      rw [Fintype.card_fin] at hDP
      have hDPQ : (∑ b,(g8RankDP0027 (S b) r:ℚ)) ≤ ∑ i,(cost i:ℚ) := by exact_mod_cast hDP
      have hPaid := (g8_actual_all_ordinary_mass0203 S t r s (D-1) (by omega : 0<r)
        hWidth (g8_actual_fibre_lengths_sum0245 part sel) hMass).trans hDPQ
      have hσ : g8StarSlope0203 t r/2=σ := by
        dsimp [g8StarSlope0203,σ,g8TailWeight2342]
        rw [div_div,div_mul_cancel₀ _ (by norm_num : (2:ℚ)≠0)]
      have hSZ : (s : ℚ)=((N-3 : ℕ):ℚ) := congrArg (fun k : ℕ => (k:ℚ)) hNs
      rw [hσ,hSZ] at hPaid
      have hCast : (2:ℚ)≤t := by exact_mod_cast ht
      have hσ1 : σ≤1 := by
        unfold σ
        apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
        have hCap : (g8RectangleCost2342 t r:ℚ) ≤ (t:ℚ)*t := by
          exact_mod_cast g8_rectangle_le_square2342 (t:ℤ) (r:ℤ)
        linarith only [hCap]
      have hOrd : ((N-3:ℕ):ℚ)+((D-1:ℕ):ℚ)-(D:ℚ)*(1-σ)≤∑ i,(cost i:ℚ) := by
        rw [Nat.cast_sub hD0,Nat.cast_one] at hPaid ⊢
        nlinarith only [hPaid,hσ1]
      have hDue : (D:ℚ)=((t:ℚ)-1)*((A:ℚ)+B-t) := by exact_mod_cast hDemand
      have hLoss : (D:ℚ)*(1-σ)+1≤((A:ℚ)-r)*((B:ℚ)-r) := by
        rw [hDue]
        by_cases hab : A≤B
        · exact g9_singleton_exact_rect_loss0203 (t:ℤ) (r:ℤ) (A:ℤ) (B:ℤ)
            (by omega) (by omega) (by omega) (by dsimp [A]; omega) (by omega)
        · have hh := g9_singleton_exact_rect_loss0203 (t:ℤ) (r:ℤ) (B:ℤ) (A:ℤ)
            (by omega) (by omega) (by omega) (by dsimp [B]; omega) (by omega)
          simpa only [Int.cast_natCast,add_comm (B:ℚ) (A:ℚ),
            mul_comm ((B:ℚ)-r) ((A:ℚ)-r)] using hh
      have hrQ : (2:ℚ)≤r := by exact_mod_cast hR
      have hmin : (1:ℚ)≤min ((r:ℚ)-1) 2 := le_min (by linarith) (by norm_num)
      have hSpecial : min (4:ℚ) (r+1) = ((min 4 (r+1) : ℕ):ℚ) := by
        push_cast
        rfl
      apply g9_dp_disjoint_normalized_bridge_budget0027 A B r N D (by omega)
        hRI hRJ hN hD0 hArea _ _ _ _ hOrd hSpecial.le
      · push_cast
        rfl
      · linarith only [hmin,hLoss]
    · have h3 : 3≤r := by omega
      have hF (b : C) : 2*(S b).length≤r+1 :=
        (Nat.mul_le_mul_left 2 (hWidth b)).trans (by omega)
      have hEdge : A*B ≤ (∑ b, g8OriginalEdgeCount0134 (S b))+4 := by
        simp_rw [g9_bridge_edge_count1300]
        rw [Finset.sum_add_distrib,←Finset.mul_sum]
        change A*B ≤ (∑ b,(S b).length)+2*(∑ b,g8OneWayStarMass0203 (S b))+4
        have hArea' : A*B=N+D := hArea.symm
        rw [hArea',g8_actual_fibre_lengths_sum0245 part sel,hMass,hNs]
        omega
      have hFlat := g9_actual_singleton_flat_occupied0245 (a • M) row col hmr hP
        part sel X Y hd hs cost hL (by rw [Fintype.card_fin]; exact h3)
        (by rw [Fintype.card_fin]; exact hRI) (by rw [Fintype.card_fin]; exact hRJ)
        (by simpa only [Fintype.card_fin] using hF) hEdge 4 ((∑ j,cost j)+4 : ℕ)
        le_rfl (by push_cast; rfl)
      rw [show min 4 (r+1)=4 by omega]
      simpa only [Fintype.card_fin] using hFlat
  exact_mod_cast hBudget

end
end RectangularH3.ThirdG9
