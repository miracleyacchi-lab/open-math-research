import AxisPivotBlock
import BinaryScope6_6

/-! One extra mark per d rows at the true critical rank, with no slack guard.
Only the tiny 6x6 width corner uses a previously checked finite atlas. -/
namespace RectangularH3.AxisGraph.Pivot
variable {a b c d q : ℕ}

theorem strict_pivot (hs : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd : 3 ≤ d) (hq : 3 ≤ q) (hL : L a b=d*q+1) :
    GridSpan a b c (expected a b c) := by
  let R := expected a b c
  let D := R-c
  have ha := hs.first
  have hb := hs.ordered₁
  have hbc := hs.ordered₂
  by_cases hN : q+(d+1) ≤ b
  · obtain ⟨hc,hb'⟩ := budget hs (by omega : 0<d) hE
    have hR : a*b=R+(L a b+d) := by unfold deficit at hE; unfold R; omega
    have hcap : R ≤ D*(q+1)+D/d := by
      have h1 : d*c ≤ D*L a b := by
        unfold D
        rw [Nat.sub_mul]
        rw [Nat.add_mul,Nat.mul_comm (L a b)] at hb'
        exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hb')
      rw [hL] at h1
      have h2 : c*d ≤ D*q*d+D := by convert h1 using 1 <;> ring
      have h4 : c-D*q ≤ D/d := by
        apply (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr
        rw [Nat.sub_mul]
        omega
      rw [Nat.mul_add,mul_one]
      omega
    have hsize := pool_size ha hb hd hq hL hR
    let T := Fin (D/d) ⊕ Fin (D%d)
    let n : T → ℕ := Sum.elim (fun _ => d*(q+1)+1) (fun _ => q+1)
    let j : T → ℕ := Sum.elim (fun _ => d) (fun _ => 1)
    have he : D/d*d+D%d = D := by rw [Nat.mul_comm,add_comm,Nat.mod_add_div]
    apply grid_of_complex
    apply assemble n j
    · rintro (i|i) <;> simp only [n,Sum.elim_inl,Sum.elim_inr] <;> omega
    · simp only [j,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      rw [he]
      exact Nat.add_sub_of_le hc |>.le
    · simp only [n,T,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      refine hcap.trans_eq ?_
      calc
        _ = (D/d*d+D%d)*(q+1)+D/d := by rw [he]
        _ = _ := by ring
    · rintro (i|i)
      · exact block ha hb hd hq hN hL hR (by omega)
      · exact single_block ha hb hd hR (by omega : 2≤q) (by omega)
  · have h : d*q+9=(d-3)*(q-3)+3*(d+q) := by
      conv_lhs => rw [show d=d-3+3 by omega,show q=q-3+3 by omega]
      rw [show d+q=(d-3)+(q-3)+6 by omega]
      ring
    unfold L at hL
    have h₁ : a = 6 := by omega
    have h₂ : b = 6 := by omega
    subst a b
    exact Binary.all_grid_6_6 hs

#print axioms strict_pivot
end RectangularH3.AxisGraph.Pivot
