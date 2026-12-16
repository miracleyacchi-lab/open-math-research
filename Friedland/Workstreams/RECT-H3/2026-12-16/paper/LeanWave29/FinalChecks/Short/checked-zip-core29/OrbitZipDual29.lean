import OrbitZipDigits29

/-! A digit-by-digit theorem for the reversed coefficient products.
The lane bound holds even for products crossing an adjacent block,
so no assumption about unrelated packed digits is necessary. -/
namespace RectangularH3.OrbitFixed28.Five.Packed
open Lanes (digit)

def dot (x : Nat) (u v : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => dot x u v j t + u t * v t * digit x (j+t)

variable {x t : Nat} {u v : Nat → Nat}

theorem product_succ (x : Nat) (u v : Nat → Nat) (t : Nat) :
    x * dual u v (t+1) = 4096 * (x * dual u v t) + u t * v t * x := by
  rw [dual,Nat.mul_add,Nat.mul_left_comm, Nat.mul_comm (u t * v t) x]

theorem step_digit (hx : Bound x 7) (hu : ∀ i, u i ≤ 4) (hv : ∀ i, v i ≤ 4) (t : Nat) :
    Bound (u t * v t * x) 112 ∧
      ∀ j, digit (u t * v t * x) j = u t * v t * digit x j := by
  have h : (u t * v t)*7 ≤ 112 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hu t) (hv t))
  obtain ⟨ha,hb⟩ := digit_mul (k:=u t*v t) hx (by omega)
  exact ⟨fun j => Nat.le_trans (ha j) h,hb⟩

theorem bound_dual (hx : Bound x 7) (hu : ∀ i, u i ≤ 4) (hv : ∀ i, v i ≤ 4)
    (ht : t ≤ 12) : Bound (x * dual u v t) (t*112) := by
  induction t with
  | zero => rw [dual,Nat.mul_zero]; exact bound_zero
  | succ t ih =>
    rw [product_succ, Nat.succ_mul t 112]
    exact bound_add (bound_shift (ih (by omega))) (step_digit hx hu hv t).1 (by omega)

theorem digit_dual (hx : Bound x 7) (hu : ∀ i, u i ≤ 4) (hv : ∀ i, v i ≤ 4)
    (ht : t ≤ 12) (j : Nat) :
    digit (x * dual u v t) (j+(t-1)) = dot x u v j t := by
  induction t with
  | zero =>
    rw [dual,Nat.mul_zero,dot]
    exact Nat.eq_zero_of_le_zero (bound_zero _)
  | succ t ih =>
    have hb := bound_dual (t:=t) hx hu hv (by omega)
    obtain ⟨ha,hc⟩ := step_digit hx hu hv t
    rw [product_succ,digit_add (bound_shift hb) ha (by omega),hc,
      Nat.add_sub_cancel,dot]
    cases t with
    | zero =>
      rw [dual, Nat.mul_zero,Nat.mul_zero,dot]
      rw [Nat.eq_zero_of_le_zero (bound_zero _)]
    | succ t =>
      rw [← Nat.add_assoc j t 1, Lanes.digit_succ,
        Nat.mul_div_cancel_left _ (by decide : 0<4096), ← ih (by omega),Nat.add_sub_cancel]

theorem tree_bound {T : FastBinary.Tree} {r m n i : Nat}
    (ht : treeValid T m 1 (fill 7 (r*n)) = true) (hi : i<m) :
    Bound (T.at i) 7 := by
  have hx := Binary.checked (Binary.checked ht 0 (Nat.zero_lt_succ _)) i hi
  simp only [FastBinary.word,Nat.zero_mul,Nat.zero_add] at hx
  exact bound_word (by decide : 7<4096) (eq_of_beq hx)

theorem full_digit {a b c s i j k r : Nat} {l : Layout} {d : Data}
    (hs : validZip d a b c r = true)
    (hi : i<a) (hj : j<b) (hk : k<c) (hr : r ≤ 12) (e : Nat) :
    let x := fun t => coeff d.x l.ax a s t i
    let y := fun t => coeff d.y l.ay b s t j
    let z := fun t => coeff d.z l.az c s t k
    digit (full l d a b c s i j k r) (r*e+(r-1)) =
      dot (d.u.at i) y z (r*e) r + dot (d.v.at j) x z (r*e) r +
      dot (d.w.at k) x y (r*e) r := by
  simp only [validZip,Bool.and_eq_true,beq_iff_eq] at hs
  obtain ⟨⟨⟨hm,_⟩,hu,hv⟩,hw⟩ := hs
  rw [hm] at hu hv hw
  have tu := tree_bound hu hi
  have tv := tree_bound hv hj
  have tw := tree_bound hw hk
  have bx := fun t => coeff_le d.x l.ax a s t i
  have by₀ := fun t => coeff_le d.y l.ay b s t j
  have bz := fun t => coeff_le d.z l.az c s t k
  have bu := bound_dual tu by₀ bz hr
  have bv := bound_dual tv bx bz hr
  have bw := bound_dual tw bx by₀ hr
  dsimp only [full]
  rw [digit_add (bound_add bu bv (by omega)) bw (by omega),
    digit_add bu bv (by omega),digit_dual tu by₀ bz hr,digit_dual tv bx bz hr,
    digit_dual tw bx by₀ hr]

#print axioms digit_dual
#print axioms full_digit
end RectangularH3.OrbitFixed28.Five.Packed
