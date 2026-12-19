import CenteredHallRegistration
import CenteredHallSlotPartition

namespace RectangularH3.Centered

theorem hall_registered_windows (n : ℕ) (hn : 0<n) (sp dp : Fin n→ℤ)
    (Q k : ℤ) (w : ℕ)
    (low : ∀ i : Fin n, hallLift n hn sp Q ((i.val:ℤ)-w)-hallLift n hn dp Q i.val≤k)
    (high : ∀ i : Fin n, k≤hallLift n hn sp Q ((i.val:ℤ)+1)-hallLift n hn dp Q ((i.val:ℤ)+1)) :
    (∀ j : ℤ, hallLift n hn sp Q j≤hallLift n hn dp Q (j+w)+k) ∧
    (∀ j : ℤ, hallLift n hn dp Q j+k≤hallLift n hn sp Q j) := by
  constructor
  · intro j
    let u := j+(w:ℤ)
    let i := hallResidue n hn u
    let q := u/(n:ℤ)
    have h₁ : j+(w:ℤ)=(i.val:ℤ)+q*n := hallLift_rep n hn u
    have h₂ : j=(i.val:ℤ)-w+q*n := by omega
    conv_lhs => rw [h₂]
    rw [h₁,hallLift_translate,hallLift_translate]
    have h := low i
    omega
  · intro j
    let u := j-1
    let i := hallResidue n hn u
    let q := u/(n:ℤ)
    have h₁ : j-1=(i.val:ℤ)+q*n := hallLift_rep n hn u
    have h₂ : j=(i.val:ℤ)+1+q*n := by omega
    conv_lhs => rw [h₂]
    conv_rhs => rw [h₂]
    rw [hallLift_translate,hallLift_translate]
    have h := high i
    omega

/-- Given the paper's short cyclic cuts, one and the same registered shift
supplies both finite slot partitions for every sender and receiver. -/
theorem hall_registered_slot_partitions (n : ℕ) (hn : 0<n) (sp dp : Fin n → ℤ)
    (Q : ℤ) (w : ℕ)
    (hS : Monotone (hallLift n hn sp Q)) (hD : Monotone (hallLift n hn dp Q))
    (short : ∀ (i : Fin n) (l : ℕ), 1≤l → l+w≤n →
      hallLift n hn dp Q ((i.val:ℤ)+l)-hallLift n hn dp Q i.val≤
        hallLift n hn sp Q ((i.val:ℤ)+l)-hallLift n hn sp Q ((i.val:ℤ)-w)) :
    ∃ k : ℤ, ∀ (i : ℤ) (j : Fin n) (mS mD : ℕ),
      hallLift n hn sp Q ((j.val:ℤ)+1)-hallLift n hn sp Q j.val=(mS:ℤ) →
      hallLift n hn dp Q (i+w+1)-hallLift n hn dp Q (i+w)=(mD:ℤ) →
      Nonempty (Fin mS ≃ (Σ d : Fin (w+1), Fin (finiteHallEdge n hn sp dp Q k j d.val).toNat)) ∧
      Nonempty (Fin mD ≃ (Σ d : Fin (w+1),
        Fin (finiteHallEdge n hn sp dp Q k (hallResidue n hn (i+d.val)) (w-d.val)).toNat)) := by
  have Sp : ∀ j, hallLift n hn sp Q (j+n)=hallLift n hn sp Q j+Q := by
    intro j
    simpa using hallLift_translate n hn sp Q j 1
  have Dp : ∀ j, hallLift n hn dp Q (j+n)=hallLift n hn dp Q j+Q := by
    intro j
    simpa using hallLift_translate n hn dp Q j 1
  obtain ⟨k,hl,hh⟩ := hall_registration_of_short_cuts n hn w _ _ Q hS hD Sp Dp short
  obtain ⟨h₁,h₂⟩ := hall_registered_windows n hn sp dp Q k w hl hh
  exact ⟨k,fun i j mS mD hs hd =>
    finiteHall_slot_partitions n hn sp dp Q k w hS hD (fun x => h₁ x.val)
      (fun x => h₂ x.val) i j mS mD hs hd⟩

#print axioms hall_registered_windows
#print axioms hall_registered_slot_partitions
end RectangularH3.Centered
