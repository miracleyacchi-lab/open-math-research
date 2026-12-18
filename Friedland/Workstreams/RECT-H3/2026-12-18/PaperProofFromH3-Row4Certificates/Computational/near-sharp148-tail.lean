namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near133 RectangularH3.EarlyTransport46
open scoped BigOperators Nat
noncomputable section

structure SharpFlexiblePure (a b c : ℕ) (off : Fin a) (y s : Fin a→ℕ) : Prop where
  shiftLo : 2≤off.val
  shiftHi : off.val+2≤a
  depth : ∀ i, 2≤degree a b c i
  width : ∀ i, degree a b c i+2≤roomMin a b c off i
  reserve : ∀ i, 2*degree a b c i+3≤owners a b c i
  fill : ∀ i, (owners a b c i-(2*degree a b c i+3)) ⌈/⌉ (roomMin a b c off i) ≤
    (owners a b c i-(2*degree a b c i+3))/(degree a b c i+1)
  bound : ∀ i, 2≤y i ∧ y i+2≤owners a b c i*degree a b c i
  equation : ∀ i, (y i:ℤ)-y ((finRotate a).symm i) =
    (owners a b c i*degree a b c i : ℕ) - demand a b c (finCycle off i) - s (finCycle off i)
  margin : ∀ g, owners a b c (firstSource (finCycle off) g)+
      owners a b c (secondSource (finRotate a) (finCycle off) g)+s g+
      (slots a b c g-1)*height (d:=degree a b c) (finRotate a) (finCycle off) g <
    N (r:=rank a b c) (M:=owners a b c) (finRotate a) g+slots a b c g

theorem grid_of_sharp_flexible_pure {n b c : ℕ}
    (ha : 12≤n+1) (hb : 65≤b)
    (hc₁ : ((n+1)+b-2)+5≤c) (hc₂ : c+6≤2*((n+1)+b-2))
    (off : Fin (n+1)) (y s : Fin (n+1)→ℕ) (h : SharpFlexiblePure (n+1) b c off y s) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  classical
  have ha2 : 2≤n+1 := by omega
  obtain ⟨bm,ct,full⟩ := near_head_bounds ha hb hc₁ hc₂
  let A := n+1
  let M := owners A b c
  let d := degree A b c
  let w := roomMin A b c off
  let R := rank A b c
  let rot := finRotate A
  let dest := finCycle off
  have hcard : Fintype.card (Σ i, Fin (M i)) = Fintype.card (Fin R) := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using balanced_owner_total100 (R:=R) (by omega : 0<A)
  let roster := Fintype.equivOfCardEq hcard
  let D (i : Fin A) : DonorPacketPlan (d i) (w i) (M i) (y i) := Classical.choice
    (donor_packets_of_scalar (h.depth i) (h.width i) (h.reserve i) (h.fill i) (h.bound i).1 (h.bound i).2)
  have hu (i : Fin A) : y i≤M i*d i := le_trans (Nat.le_add_right _ 2) (h.bound i).2
  refine grid_of_paired_donors_sharp D rot dest roster (rotate_no_fix100 ha2)
    (shift_outside off h.shiftLo h.shiftHi) bm ct full ?_ ?_ s hu h.equation h.margin
  · intro i
    have hi := full (rot i)
    change b≤M (rot i)+M (rot.symm (rot i)) at hi
    rw [rot.symm_apply_apply] at hi
    have hm := bm (rot i)
    change M (rot i)≤b at hm
    change b-M (rot i)+(M i+M (rot i)-b) = M i
    omega
  · intro i
    exact ⟨min_le_left _ _,min_le_right _ _⟩


def y1365104 (i : Fin 13) : ℕ :=
  ([2,13,30,30,30,2,13,30,30,30,30,30,30] : List ℕ)[i.val]!
def slack1365104 (i : Fin 13) : ℕ :=
  ([20,11,0,0,10,20,11,0,0,10,20,11,27] : List ℕ)[i.val]!

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem witness1365104 : SharpFlexiblePure 13 65 104 2 y1365104 slack1365104 := by
  constructor <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem balanced148_misses1365104 : selectPure (n:=12) 65 104 = none := by decide

theorem grid1365104_sharp : GridSpan 13 65 104 (expected 13 65 104) :=
  grid_of_sharp_flexible_pure (n:=12) (by decide) (by decide) (by decide) (by decide)
    _ _ _ witness1365104

#print axioms grid_of_sharp_flexible_pure
#print axioms grid1365104_sharp
#print axioms balanced148_misses1365104
end
end RectangularH3.SmallWide.Near134
