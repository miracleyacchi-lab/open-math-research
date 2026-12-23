import EvenTwoRowSlackBudget1520

namespace RectangularH3.AxisGraph
open scoped BigOperators
noncomputable section

/-- In the odd d branch one colour has even mark count and all others
odd. Only one coefficient of integer capacity is lost in a two-row
period. Every mark and auxiliary root is supplied by the existing
literal AxisGraph multicolour construction. -/
theorem odd_two_row_slack_counts1550 {a b m s : ℕ}
    (ha : 4≤a) (hs : 2≤s) (hm : 5≤m) (hsm : s≤m)
    (htb : 2*m+2≤b) (he : (2*s+1)*m+s+1≤L a b+(2*s+1)) :
    MultiColourBudget1338 a b (2*s+1) (2*m+1) 2 := by
  let hp : 0<2*s+2 := by omega
  let x (g : Fin (2*s+2)) := visits (m-s) hp g
  let base (g : Fin (2*s+2)) : ℕ := if g=0 then 0 else 1
  let n (g : Fin (2*s+2)) := base g+2*x g
  let D (g : Fin (2*s+2)) := m-x g-base g
  have hx (g : Fin (2*s+2)) : 3*x g≤m-2 := by
    have h0 := visits_le (m-s) hp g
    change x g ≤ (m-s-1)/(2*s+2)+1 at h0
    have hq : 5*((m-s-1)/(2*s+2))≤m-s-1 :=
      (Nat.mul_le_mul_right _ (by omega : 5≤2*s+2)).trans (Nat.mul_div_le _ _)
    have hq' : 3*((m-s-1)/(2*s+2)+1)≤m-2 := by omega
    exact (Nat.mul_le_mul_left _ h0).trans hq'
  have hb (g : Fin (2*s+2)) : base g≤1 := by dsimp [base]; split <;> omega
  have hxs : ∑ g,x g=m-s := visits_sum _ _
  have hbase : ∑ g,base g=2*s+1 := by
    rw [Fin.sum_univ_succ]
    simp [base]
  have hn : ∑ g,n g=2*m+1 := by
    calc
      _ = (2*s+1)+2*(m-s) := by
        simp only [n,Finset.sum_add_distrib,←Finset.mul_sum,hxs,hbase]
      _ = _ := by omega
  have hD (g : Fin (2*s+2)) : D g+x g+base g=m := by
    dsimp [D]
    have := hx g
    have := hb g
    omega
  have hsum : (∑ g,D g)+(m-s)+(2*s+1)=(2*s+2)*m := by
    have h : (∑ g,(D g+x g+base g))=∑ _ : Fin (2*s+2),m :=
      Finset.sum_congr rfl (fun g _=>hD g)
    simpa only [Finset.sum_add_distrib,hxs,hbase,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] using h
  have hf : (2*s+2)*m=(2*s+1)*m+m := by ring
  rw [hf] at hsum
  have hemi : Fintype.card {g : Fin (2*s+2) // n g=0}≤1 := by
    let f : {g : Fin (2*s+2) // n g=0}→Fin 1 := fun _=>0
    have hzero (g : {g : Fin (2*s+2) // n g=0}) : g.val=0 := by
      by_contra h
      have he : base g.val=1 := if_neg h
      have hnz := g.property
      dsimp [n] at hnz
      omega
    have hi : Function.Injective f := by
      intro g h _
      apply Subtype.ext
      rw [hzero g,hzero h]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi
  have hslots : (∑ g : Fin (2*s+2),D g) ≤ b+(a-3) := by
    have hsum' : (∑ g : Fin (2*s+2),D g)+(2*s+1)=(2*s+1)*m+s := by omega
    have hS : (∑ g : Fin (2*s+2),D g)+1≤L a b := by omega
    have hL : L a b=b+(a-3)+1 := by unfold L; omega
    rw [hL] at hS
    omega
  have hBase : (2*m+1)+Fintype.card {g : Fin (2*s+2) // n g=0}≤b := by
    calc _ ≤ (2*m+1)+1 := Nat.add_le_add_left hemi _
         _ ≤ b := by omega
  refine multi_colour_budget_of_counts1338 n D hn hslots ?_ hBase ?_
  · intro g
    have := hx g
    have := hb g
    dsimp [n,D]
    omega
  · intro g
    have := hx g
    have := hb g
    dsimp [n,D]
    omega

#print axioms odd_two_row_slack_counts1550
end
end RectangularH3.AxisGraph
