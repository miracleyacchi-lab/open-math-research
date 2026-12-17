import NearCanonicalData134

/-! The exact scalar successful gate of NEAR12 §1, without any
certificate masks or free choice of raw tangent directions. -/
namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near133 RectangularH3.EarlyTransport46
open scoped BigOperators Nat
noncomputable section

structure PureGate (a b c : ℕ) (off : Fin a) : Prop where
  shiftLo : 2≤off.val
  shiftHi : off.val+2≤a
  depth : ∀ i, 2≤degree a b c i
  width : ∀ i, degree a b c i+2≤roomMin a b c off i
  reserve : ∀ i, 2*degree a b c i+3≤owners a b c i
  fill : ∀ i, (owners a b c i-(2*degree a b c i+3)) ⌈/⌉ (roomMin a b c off i) ≤
    (owners a b c i-(2*degree a b c i+3))/(degree a b c i+1)
  intersection : ∀ i j, 2-inclusivePrefix (delta a b c off) i ≤
    ((owners a b c j*degree a b c j : ℕ):ℤ)-2-inclusivePrefix (delta a b c off) j
  margin : ∀ g, owners a b c (firstSource (finCycle off) g)+
      owners a b c (secondSource (finRotate a) (finCycle off) g)+slacks a b c g+
      slots a b c g*height (d:=degree a b c) (finRotate a) (finCycle off) g ≤
    N (r:=rank a b c) (M:=owners a b c) (finRotate a) g

theorem grid_of_pure_gate {n b c : ℕ} (off : Fin (n+1)) (h : PureGate (n+1) b c off)
    (bm : ∀ g, owners (n+1) b c g ≤ b)
    (ct : ∀ g, owners (n+1) b c g+owners (n+1) b c ((finRotate (n+1)).symm g) ≤ c)
    (full : ∀ g, b ≤ owners (n+1) b c g+owners (n+1) b c ((finRotate (n+1)).symm g)) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  classical
  have ha : 2≤n+1 := by have hh := h.shiftHi; omega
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
  obtain ⟨y,hy,hcyc,⟨D⟩⟩ := construct_cyclic_donors M d w (delta A b c off)
    (canonical_delta_zero ha off bm ct full) h.intersection h.depth h.width h.reserve h.fill
  refine grid_of_paired_donors D rot dest roster (rotate_no_fix100 ha)
    (shift_outside off h.shiftLo h.shiftHi) bm ct full ?_ ?_ (slacks A b c)
    (fun i => by have hh := (hy i).2; omega) hcyc h.margin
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

#print axioms grid_of_pure_gate
end
end RectangularH3.SmallWide.Near134
