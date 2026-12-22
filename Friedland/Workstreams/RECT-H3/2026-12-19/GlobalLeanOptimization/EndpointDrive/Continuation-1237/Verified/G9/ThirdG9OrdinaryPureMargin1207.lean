import ThirdG8ActualOrdinaryMass0203
import ThirdG8ActualFlatMargin0134
import ThirdG8ActualRankOneBook0245
import ThirdG9ActualSingletonMargin0203

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
private theorem g8_original_edges_readback0330 (xs : List Bool) :
    g8OriginalEdgeCount0134 xs = xs.length + 2*g8OneWayStarMass0203 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [g8OriginalEdgeCount0134,g8OneWayStarMass0203,List.length_cons,
      Bool.false_eq_true,if_false,if_true,ih] <;> omega

/-- The even-demand singleton uses the original ordinary chronological
book only. Its full D directions are counted once; there is no bridge
term to donate to this projector. The inequality covers all positive
ranks on the same selected original roster. -/
theorem g9_actual_singleton_pure_dp_margin1207
    {C : Type*} [Fintype C] {s : ℕ} (part : ℕ → C) (sel : ℕ → Prop)
    (A B t D r : ℕ) (ht : 2≤t) (hr : 0<r) (hra : r≤A)
    (hA : 2*t≤A) (hB : A≤B) (hS : A+B-1≤s) (hArea : s+D=A*B)
    (hDemand : (D:ℤ)=(t-1:ℤ)*((A:ℤ)+B-t))
    (hWidth : ∀ b, (g8ActualFibreSelections0134 (s:=s) part sel b).length≤t)
    (hMass : 2*(∑ b, g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=s) part sel b))=D) :
    r*(A+B-r)-1 < ∑ b, g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) r := by
  classical
  let S := g8ActualFibreSelections0134 (s:=s) part sel
  have hLen : (∑ b, (S b).length)=s := g8_actual_fibre_lengths_sum0245 part sel
  by_cases h1 : r=1
  · subst r
    simp_rw [g8_actual_rank_one_paid0245]
    rw [hLen]
    omega
  by_cases hl : r+2≤2*t
  · have h2 : 2≤r := by omega
    let σ : ℚ := ((g8RectangleCost2342 t r:ℚ)-t)/((t:ℚ)*((t:ℚ)-1))
    have hσ : g8StarSlope0203 t r/2=σ := by
      dsimp [g8StarSlope0203,σ,g8TailWeight2342]
      rw [div_div,div_mul_cancel₀ _ (by norm_num : (2:ℚ)≠0)]
    have hDue : (D:ℚ)=((t:ℚ)-1)*((A:ℚ)+B-t) := by exact_mod_cast hDemand
    have hm := g9_singleton_exact_rect_loss0203 (t:ℤ) (r:ℤ) (A:ℤ) (B:ℤ)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    change (((t:ℚ)-1)*((A:ℚ)+B-t))*(1-σ)+1≤((A:ℚ)-r)*((B:ℚ)-r) at hm
    rw [←hDue] at hm
    have hPaid := g8_actual_all_ordinary_mass0203 S t r s D hr hWidth hLen hMass
    rw [hσ] at hPaid
    have hAQ : (s:ℚ)+D=(A:ℚ)*B := by exact_mod_cast hArea
    let m := ∑ b, g8RankDP0027 (S b) r
    have hMQ : (s:ℚ)+σ*D≤m := by
      dsimp only [m]
      exact_mod_cast hPaid
    have hQ : (r:ℚ)*((A:ℚ)+B-r)≤m := by
      nlinarith only [hm,hMQ,hAQ]
    have hh : r*(A+B-r)≤m := by
      have he : ((r*(A+B-r):ℕ):ℚ)≤m := by
        rw [Nat.cast_mul,Nat.cast_sub (by omega : r≤A+B),Nat.cast_add]
        exact hQ
      exact_mod_cast he
    have hp : 0<r*(A+B-r) := Nat.mul_pos hr (by omega)
    change r*(A+B-r)-1<m
    omega
  · have hHigh : 2*t≤r+1 := by omega
    have hF (b : C) : 2*(S b).length≤r+1 :=
      (Nat.mul_le_mul_left 2 (hWidth b)).trans hHigh
    have hEdge : A*B ≤ ∑ b, g8OriginalEdgeCount0134 (S b) := by
      simp_rw [g8_original_edges_readback0330]
      rw [Finset.sum_add_distrib, ←Finset.mul_sum, hLen, hMass]
      omega
    exact g8_full_edge_flat_strict0134 S A B r hr hra (hra.trans hB) hF hEdge


end RectangularH3.ThirdG9
