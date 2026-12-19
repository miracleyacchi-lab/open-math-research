import CenteredHallWindowShift
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace RectangularH3.Centered

/-- Rank-free periodic transport. Edge d connects sender j to receiver j+d.
The permitted offsets are 0,…,w. -/
def hallEdge (S D : ℤ → ℤ) (k j : ℤ) (d : ℕ) : ℤ :=
  hallOverlap (S j) (S (j+1)) (D (j+d)+k) (D (j+d+1)+k)

theorem overlap_translate (l h x y z : ℤ) :
    hallOverlap (l+z) (h+z) (x+z) (y+z) = hallOverlap l h x y := by
  unfold hallOverlap
  omega

theorem hallEdge_period (S D : ℤ → ℤ) (k p Q j : ℤ) (d : ℕ)
    (hS : ∀ i, S (i+p)=S i+Q) (hD : ∀ i, D (i+p)=D i+Q) :
    hallEdge S D k (j+p) d=hallEdge S D k j d := by
  unfold hallEdge
  rw [hS,show j+p+1=j+1+p by ring,hS,
    show j+p+(d:ℤ)=j+(d:ℤ)+p by ring,hD (j+d),
    show j+(d:ℤ)+p+1=j+(d:ℤ)+1+p by ring,hD]
  simpa only [add_right_comm _ Q k] using
    overlap_translate (S j) (S (j+1)) (D (j+d)+k) (D (j+d+1)+k) Q

theorem hallEdge_col_sum (S D : ℤ → ℤ) (k j : ℤ) (w : ℕ)
    (hS : Monotone S) (hD : Monotone D)
    (lower : ∀ i, S i≤D (i+w)+k)
    (upper : ∀ i, D i+k≤S i) :
    (∑ d ∈ Finset.range (w+1), hallEdge S D k j d)=S (j+1)-S j := by
  let P : ℕ → ℤ := fun d => D (j+d)+k
  have hp : Monotone P := by
    intro m n h
    have h' : (m:ℤ)≤n := by exact_mod_cast h
    have h0 := hD (show j+(m:ℤ)≤j+(n:ℤ) by omega)
    change D (j+(m:ℤ))+k≤D (j+(n:ℤ))+k
    omega
  have hp' : S (j+1) ≤ P (0+(w+1)) := by
    unfold P
    rw [Nat.zero_add, Nat.cast_succ]
    rw [show j + ((w:ℤ)+1) = j+1+w by ring]
    exact lower (j+1)
  have hc := hallOverlap_sum_cover P hp (hS (by omega : j≤j+1))
    0 (w+1) (by simpa [P] using upper j) hp'
  simpa [hallEdge, P, add_assoc] using hc

theorem hallEdge_row_sum (S D : ℤ → ℤ) (k i : ℤ) (w : ℕ)
    (hS : Monotone S) (hD : Monotone D)
    (lower : ∀ j, S j≤D (j+w)+k)
    (upper : ∀ j, D j+k≤S j) :
    (∑ d ∈ Finset.range (w+1), hallEdge S D k (i+d) (w-d)) =
      D (i+w+1)-D (i+w) := by
  let P : ℕ → ℤ := fun d => S (i+d)
  have hp : Monotone P := by
    intro m n h
    apply hS
    have h' : (m:ℤ)≤n := by exact_mod_cast h
    omega
  have hend : D (i+w+1)+k≤P (0+(w+1)) := by
    simpa [P, add_assoc] using upper (i+w+1)
  have hd : D (i+w)+k≤D (i+w+1)+k := by
    have hh := hD (show i+(w:ℤ)≤i+w+1 by omega)
    omega
  have hc := hallOverlap_sum_cover P hp hd
    0 (w+1) (by simpa [P] using lower i) hend
  calc
    _ = ∑ d ∈ Finset.range (w+1),
      hallOverlap (D (i+w)+k) (D (i+w+1)+k) (P (0+d)) (P (0+d+1)) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hle : d≤w := by have := Finset.mem_range.mp hd; omega
        unfold hallEdge P
        rw [Nat.cast_sub hle, show i+(d:ℤ)+(w-d)=i+w by ring,hallOverlap_comm]
        simp [add_assoc]
    _ = _ := by rw [hc]; ring

/-- If the residue windows are registered, disallowed integer sender/receiver
pairs have empty intersections, not just zero total after cancellation. -/
theorem hallEdge_forbidden (S D : ℤ → ℤ) (k i j : ℤ) (w : ℕ)
    (hS : Monotone S) (hD : Monotone D)
    (lower : ∀ t, S t≤D (t+w)+k)
    (upper : ∀ t, D t+k≤S t)
    (bad : i<j ∨ j+w<i) :
    hallOverlap (S j) (S (j+1)) (D i+k) (D (i+1)+k)=0 := by
  apply hallOverlap_eq_zero_of_outside
  rcases bad with h | h
  · left
    exact (upper (i+1)).trans (hS (by omega))
  · right
    have hh := hD (show j+1+(w:ℤ)≤i by omega)
    have hj := lower (j+1)
    omega

def hallResidue (n : ℕ) (hn : 0<n) (i : ℤ) : Fin n :=
  ⟨(i%(n:ℤ)).toNat, by
    have hp : 0<(n:ℤ) := by exact_mod_cast hn
    have h0 := Int.emod_nonneg i (ne_of_gt hp)
    have h1 := Int.emod_lt_of_pos i hp
    omega⟩

def hallLift (n : ℕ) (hn : 0<n) (p : Fin n → ℤ) (Q i : ℤ) : ℤ :=
  p (hallResidue n hn i)+(i/(n:ℤ))*Q

/-- Signed winding-number identity. Both cumulative prefixes are lifted
using the same integer period sum. -/
theorem hallLift_translate (n : ℕ) (hn : 0<n) (p : Fin n → ℤ) (Q i m : ℤ) :
    hallLift n hn p Q (i + m*n)=hallLift n hn p Q i+m*Q := by
  have hp : 0<(n:ℤ) := by exact_mod_cast hn
  have hm : hallResidue n hn (i+m*n)=hallResidue n hn i := by
    apply Fin.ext
    simp [hallResidue]
  unfold hallLift
  rw [hm,Int.add_mul_ediv_right _ _ (ne_of_gt hp)]
  ring

/-- Both transport inequalities extend from the residue range to all integers.
Thus no inequalities for additional periods are stored. -/
theorem hallLift_windows (n : ℕ) (hn : 0<n) (sp dp : Fin n → ℤ) (Q k : ℤ) (w : ℕ)
    (low : ∀ j : Fin n, hallLift n hn sp Q (j.val:ℤ) ≤
       hallLift n hn dp Q ((j.val:ℤ)+w)+k)
    (high : ∀ j : Fin n, hallLift n hn dp Q (j.val:ℤ)+k ≤
       hallLift n hn sp Q (j.val:ℤ)) :
    (∀ j, hallLift n hn sp Q j≤hallLift n hn dp Q (j+w)+k) ∧
    (∀ j, hallLift n hn dp Q j+k≤hallLift n hn sp Q j) := by
  have rep (j : ℤ) : j=(hallResidue n hn j).val+(j/(n:ℤ))*n := by
    have hp : 0<(n:ℤ) := by exact_mod_cast hn
    simp only [hallResidue,Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp))]
    exact (Int.emod_add_ediv_mul _ _).symm
  constructor
  · intro j
    specialize low (hallResidue n hn j)
    conv_lhs => rw [rep j]
    rw [hallLift_translate]
    have he : j + (w:ℤ)=(hallResidue n hn j).val+w+(j/(n:ℤ))*n := by
      conv_lhs => rw [rep j]
      ring
    rw [he,hallLift_translate]
    omega
  · intro j
    specialize high (hallResidue n hn j)
    conv_lhs => rw [rep j]
    conv_rhs => rw [rep j]
    rw [hallLift_translate,hallLift_translate]
    omega

#print axioms hallEdge_period
#print axioms hallEdge_col_sum
#print axioms hallEdge_row_sum
#print axioms hallEdge_forbidden
#print axioms hallLift_windows
end RectangularH3.Centered
