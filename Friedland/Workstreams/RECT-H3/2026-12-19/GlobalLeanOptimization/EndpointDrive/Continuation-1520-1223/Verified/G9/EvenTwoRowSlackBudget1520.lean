import HalfRemainderGrid1338

namespace RectangularH3.AxisGraph
open scoped BigOperators
noncomputable section

/-- The exact half-remainder count construction needs only an abstract
integer shape of length L₀. Embed its integer budget into the larger
actual slot set; no physical mark or pair witness is transported between
different shapes. -/
theorem even_two_row_slack_counts1520 {a b m s : ℕ}
    (ha : 4≤a) (hs2 : 2≤s) (hm : 5≤m) (hsm : s≤m)
    (htb : 2*m+1≤b) (he : s*(2*m+1)≤L a b+2*s) :
    MultiColourBudget1338 a b (2*s) (2*m+1) 2 := by
  let L0 := s*(2*m-1)
  have hsplit : s*(2*m+1)=L0+2*s := by
    calc
      _ = s*((2*m-1)+2) := by rw [show 2*m+1=(2*m-1)+2 by omega]
      _ = _ := by dsimp [L0]; ring
  have hL0bound : L0≤L a b := by omega
  have hL0size : 2*m+3≤L0 := by
    have h := Nat.mul_le_mul_right (2*m-1) hs2
    dsimp [L0]
    omega
  let b0 := min b (L0-2)
  let a0 := L0-b0+2
  have hb0 : b0≤b := min_le_left _ _
  have hb0' : b0≤L0-2 := min_le_right _ _
  have ht0 : 2*m+1≤b0 :=
    le_min htb (by omega)
  have ha0 : 4≤a0 := by dsimp [a0]; omega
  have hL0 : L a0 b0=L0 := by unfold L; dsimp [a0]; omega
  have he0 : s*(2*m+1)=L a0 b0+2*s := by rw [hL0]; exact hsplit
  obtain ⟨n,D,hn,hslots,hroom,hbase,hbc⟩:=
    half_remainder_colour_counts1338 ha0 hs2 hm hsm ht0 he0
  refine multi_colour_budget_of_counts1338 n D hn ?_ hroom ?_ hbc
  · have hsmall : b0+(a0-3)=L0-1 := by unfold L at hL0; omega
    have hbig : L a b-1=b+(a-3) := by unfold L; omega
    omega
  · omega

#print axioms even_two_row_slack_counts1520
end
end RectangularH3.AxisGraph
