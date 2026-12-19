import CenteredHallCyclicMarginals

open scoped BigOperators
namespace RectangularH3.Centered

theorem hallLift_rep (n : ℕ) (hn : 0<n) (j : ℤ) :
    j=(hallResidue n hn j).val+(j/(n:ℤ))*n := by
  have hp : 0<(n:ℤ) := by exact_mod_cast hn
  simp only [hallResidue,Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp))]
  exact (Int.emod_add_ediv_mul _ _).symm

/-- A monotone prefix on one period extends monotonically through the seam
when the last-to-first step is non-negative. -/
theorem hallLift_monotone (n : ℕ) (hn : 0<n) (p : Fin n → ℤ) (Q : ℤ)
    (hp : Monotone p) (hQ : 0≤Q)
    (seam : ∀ i j, p i≤p j+Q) :
    Monotone (hallLift n hn p Q) := by
  intro i j hij
  have hn' : 0<(n:ℤ) := by exact_mod_cast hn
  have hed := Int.ediv_le_ediv hn' hij
  unfold hallLift
  by_cases h : i/(n:ℤ)=j/(n:ℤ)
  · have hi := hallLift_rep n hn i
    have hj := hallLift_rep n hn j
    rw [h] at hi
    have hFin : hallResidue n hn i≤hallResidue n hn j := by
      change (hallResidue n hn i).val≤(hallResidue n hn j).val
      omega
    rw [h]
    exact add_le_add_left (hp hFin) _
  · have hlt : i/(n:ℤ)+1≤j/(n:ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_right hlt hQ
    rw [add_mul,one_mul] at hm
    have hs := seam (hallResidue n hn i) (hallResidue n hn j)
    omega

def finiteHallEdge (n : ℕ) (hn : 0<n) (sp dp : Fin n → ℤ) (Q k : ℤ)
    (sender : Fin n) (offset : ℕ) : ℤ :=
  hallEdge (hallLift n hn sp Q) (hallLift n hn dp Q) k sender.val offset

/-- Restore the integral lift with exactly the same edge multiplicity.
No matrix or explicit matching is stored. -/
theorem finiteHallEdge_wrap (n : ℕ) (hn : 0<n) (sp dp : Fin n → ℤ) (Q k j : ℤ) (d : ℕ) :
    finiteHallEdge n hn sp dp Q k (hallResidue n hn j) d =
      hallEdge (hallLift n hn sp Q) (hallLift n hn dp Q) k j d := by
  let r : ℤ := (hallResidue n hn j).val
  let q := j/(n:ℤ)
  have hrep : j=r+q*n := hallLift_rep n hn j
  change hallEdge (hallLift n hn sp Q) (hallLift n hn dp Q) k r d = _
  rw [hrep]
  symm
  exact hallEdge_period _ _ _ _ _ _ _
    (fun i => hallLift_translate n hn sp Q i q)
    (fun i => hallLift_translate n hn dp Q i q)

theorem finiteHallEdge_col_sum (n : ℕ) (hn : 0<n) (sp dp : Fin n → ℤ)
    (Q k : ℤ) (w : ℕ)
    (hS : Monotone (hallLift n hn sp Q)) (hD : Monotone (hallLift n hn dp Q))
    (low : ∀ j : Fin n, hallLift n hn sp Q (j.val:ℤ) ≤
       hallLift n hn dp Q ((j.val:ℤ)+w)+k)
    (high : ∀ j : Fin n, hallLift n hn dp Q (j.val:ℤ)+k ≤
       hallLift n hn sp Q (j.val:ℤ))
    (j : Fin n) :
    (∑ d ∈ Finset.range (w+1), finiteHallEdge n hn sp dp Q k j d) =
      hallLift n hn sp Q ((j.val:ℤ)+1)-hallLift n hn sp Q j.val := by
  obtain ⟨l,h⟩ := hallLift_windows n hn sp dp Q k w low high
  exact hallEdge_col_sum _ _ _ _ _ hS hD l h

theorem finiteHallEdge_row_sum (n : ℕ) (hn : 0<n) (sp dp : Fin n → ℤ)
    (Q k : ℤ) (w : ℕ)
    (hS : Monotone (hallLift n hn sp Q)) (hD : Monotone (hallLift n hn dp Q))
    (low : ∀ j : Fin n, hallLift n hn sp Q (j.val:ℤ) ≤
       hallLift n hn dp Q ((j.val:ℤ)+w)+k)
    (high : ∀ j : Fin n, hallLift n hn dp Q (j.val:ℤ)+k ≤
       hallLift n hn sp Q (j.val:ℤ))
    (i : ℤ) :
    (∑ d ∈ Finset.range (w+1),
      finiteHallEdge n hn sp dp Q k (hallResidue n hn (i+d)) (w-d)) =
      hallLift n hn dp Q (i+w+1)-hallLift n hn dp Q (i+w) := by
  obtain ⟨l,h⟩ := hallLift_windows n hn sp dp Q k w low high
  simp only [finiteHallEdge_wrap]
  exact hallEdge_row_sum _ _ _ _ _ hS hD l h

#print axioms hallLift_monotone
#print axioms finiteHallEdge_wrap
#print axioms finiteHallEdge_col_sum
#print axioms finiteHallEdge_row_sum
end RectangularH3.Centered
