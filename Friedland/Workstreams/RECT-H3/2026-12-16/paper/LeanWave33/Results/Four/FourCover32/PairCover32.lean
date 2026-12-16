import PairTransportCore32

/-! From the cyclic endpoint proof to all polynomial coefficient cells.
Only the endpoint and internal implications for a single bin need to
be supplied by later field-valued interpolation results. -/
namespace RectangularH3.Four.PairedTransport
universe u
variable {A : Type u} {k l n v q δ : Nat}

/-- A chain from coordinate 0 to the last coordinate covers every
intermediate point by a closed consecutive interval. Repeated and even
backtracking cuts require no strict monotonicity. -/
theorem visit (a : Nat → Fin k) (ha : (a 0).val=0)
    (j : Nat) (hj : 0<j) (p : Fin k) (hp : p.val ≤ (a j).val) :
    ∃ r,r<j ∧ (a r).val ≤ p.val ∧ p.val ≤ (a (r+1)).val := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : (a j).val ≤ p.val
    · exact ⟨j,Nat.lt_succ_self _,he,hp⟩
    · have hj' : 0<j := by
        by_cases hz : j=0
        · rw [hz,ha] at he
          omega
        · omega
      obtain ⟨r,hr,hr',hr''⟩ := ih hj' (by omega)
      exact ⟨r,by omega,hr',hr''⟩

theorem all_cells (Z : A → Prop) (hv : v<l) (hn : 0<n)
    (s w : Nat → Nat) (a : Nat → Fin k) (X : Fin k → Fin l → A)
    (ha : (a 0).val=0) (hb : (a n).val+1=k)
    (h₀ : s 0=l) (hδ : s n=δ)
    (cuts : ∀ j,j<n → Cut q v l (s j) (s (j+1)) (w j))
    (rows : ∀ j,j<n → Next Z q v (w j) (X (a j)) (X (a (j+1))))
    (inside : ∀ j,j<n → (∀ i,Z (X (a j) i)) → (∀ i,Z (X (a (j+1)) i)) →
      ∀ p : Fin k,(a j).val ≤ p.val → p.val ≤ (a (j+1)).val → ∀ i,Z (X p i))
    (extra : Tail Z δ (X (a n)) → ∀ i,Z (X (a n) i)) :
    ∀ p i,Z (X p i) := by
  have hs := endpoints Z hv s w (fun j => X (a j)) h₀ cuts rows
    (fun h => extra (by rw [←hδ];exact h))
  intro p
  obtain ⟨r,hr,ha',hb'⟩ := visit a ha n hn p (by omega)
  exact inside r hr (hs r (by omega)) (hs (r+1) hr) p ha' hb'

#print axioms visit
#print axioms all_cells
end RectangularH3.Four.PairedTransport
