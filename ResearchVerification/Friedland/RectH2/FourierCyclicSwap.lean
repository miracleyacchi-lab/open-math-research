import ResearchVerification.Friedland.RectH2.FourierUncrossing
import ResearchVerification.Friedland.RectH2.FourierMinor

/-! cdf0c916 §2: the finite-permutation part of the original periodic
uncrossing proof. The boundary shift δ is either 0 or L (or any multiple
of L). This draft still needs the ordered-list lift and determinant join. -/
namespace ResearchVerification.Friedland.RectH2.FourierCyclicSwap
open scoped BigOperators
open FourierUncrossing

variable {I : Type*}

def displacement (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) (i : I) : ℤ :=
  (b (s i) - a i) % L

def liftedOutput (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) (i : I) : ℤ :=
  a i + displacement L a b s i

def admissible (L m : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) : Prop :=
  ∀ i, displacement L a b s i ≤ m

private theorem lift_mod (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) (i : I) :
    liftedOutput L a b s i ≡ b (s i) [ZMOD L] := by
  unfold liftedOutput displacement
  have h := (Int.mod_modEq (b (s i) - a i) L).add_left (a i)
  rw [show a i + (b (s i) - a i) = b (s i) by ring] at h
  exact h

section
variable [DecidableEq I]

/-- Uniqueness of the canonical displacement after exchanging two lifted
outputs; the period correction is preserved even at the wrap boundary. -/
private theorem exchanged_displacement (L : ℤ) (a b : I → ℤ)
    (s : Equiv.Perm I) (i j : I) (δ : ℤ) (hδ : δ ≡ 0 [ZMOD L])
    (h0 : 0 ≤ liftedOutput L a b s j + δ - a i)
    (h1 : liftedOutput L a b s j + δ - a i < L) :
    displacement L a b ((Equiv.swap i j).trans s) i =
      liftedOutput L a b s j + δ - a i := by
  have h := ((lift_mod L a b s j).add hδ).sub_right (a i)
  have hm : liftedOutput L a b s j + δ - a i ≡ b (s j) - a i [ZMOD L] := by
    simpa only [add_zero] using h
  have he := hm.eq
  rw [Int.emod_eq_of_lt h0 h1] at he
  change (b (s (Equiv.swap i j i)) - a i) % L = _
  rw [Equiv.swap_apply_left]
  exact he.symm

end

variable [Fintype I]

def total (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) : ℤ :=
  ∑ i, displacement L a b s i

def squares (L : ℤ) (a b : I → ℤ) (s : Equiv.Perm I) : ℤ :=
  ∑ i, displacement L a b s i ^ 2

/-- The nonnegative edge exponent used by the determinant draft. -/
def edgeDisplacement (L : ℤ) (a b : I → ℤ) (i j : I) : ℕ :=
  ((b i - a j) % L).toNat

/-- The natural-number polynomial exponent is exactly the weighted
integer cost of the periodic matching. -/
theorem nat_cost_cast (L : ℤ) (hL : 0 < L) (a b : I → ℤ)
    (W : ℕ) (s : Equiv.Perm I) :
    (FourierMinor.cost (edgeDisplacement L a b) W s : ℤ) =
      (W : ℤ) * total L a b s + squares L a b s := by
  unfold FourierMinor.cost total squares
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold edgeDisplacement displacement
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hL))]

variable [DecidableEq I]

/-- The two-term change in a finite sum. This is needed because the
periodic exchange changes two residue classes, not infinitely many terms. -/
private theorem sum_two_change (i j : I) (hij : i ≠ j) (f g : I → ℤ)
    (h : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    (∑ k, g k) - (∑ k, f k) = g i + g j - (f i + f j) := by
  classical
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset I).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have split (v : I → ℤ) : (∑ k, v k) =
      (∑ k ∈ ((Finset.univ : Finset I).erase i).erase j, v k) + v j + v i := by
    rw [Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ hi]
  have ht : (∑ k ∈ ((Finset.univ : Finset I).erase i).erase j, g k) =
      ∑ k ∈ ((Finset.univ : Finset I).erase i).erase j, f k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hj' := Finset.mem_erase.mp hk
    have hi' := Finset.mem_erase.mp hj'.2
    exact h k hi'.1 hj'.1
  rw [split g, split f, ht]
  ring

/-- A descent in the periodically lifted matching gives an admissible
finite permutation with identical first cost and strictly smaller second
cost. No independent-edge assumption is made. -/
theorem swap_descent (L m : ℤ) (a b : I → ℤ) (s : Equiv.Perm I)
    (i j : I) (hij : i ≠ j) (hL : 0 < L) (hm : m < L)
    (ha : admissible L m a b s) (δ : ℤ) (hδ : δ ≡ 0 [ZMOD L])
    (hx : a i < a j + δ)
    (hy : liftedOutput L a b s j + δ < liftedOutput L a b s i) :
    let s' := (Equiv.swap i j).trans s
    admissible L m a b s' ∧ total L a b s' = total L a b s ∧
      squares L a b s' < squares L a b s := by
  let s' := (Equiv.swap i j).trans s
  let x := a i
  let x' := a j + δ
  let y := liftedOutput L a b s i
  let y' := liftedOutput L a b s j + δ
  have hd₀ : y - x = displacement L a b s i := by
    dsimp [x,y,liftedOutput]
    ring
  have hd₁ : y' - x' = displacement L a b s j := by
    dsimp [x',y',liftedOutput]
    ring
  have hn (k : I) : 0 ≤ displacement L a b s k :=
    Int.emod_nonneg _ (ne_of_gt hL)
  obtain ⟨h₀,h₁,hs,hq⟩ := uncross x x' y y' m hx hy
    (by rw [hd₀]; exact hn i) (by rw [hd₀]; exact ha i)
    (by rw [hd₁]; exact hn j) (by rw [hd₁]; exact ha j)
  have he₀ : displacement L a b s' i = y' - x :=
    exchanged_displacement L a b s i j δ hδ h₀.1 (lt_of_le_of_lt h₀.2 hm)
  have hneg : -δ ≡ 0 [ZMOD L] := by simpa only [neg_zero] using hδ.neg
  have h₂ : liftedOutput L a b s i + (-δ) - a j = y - x' := by
    dsimp [y,x']
    ring
  have hsame : (Equiv.swap j i).trans s = s' := by
    change (Equiv.swap j i).trans s = (Equiv.swap i j).trans s
    rw [Equiv.swap_comm j i]
  have he₁ : displacement L a b s' j = y - x' := by
    have h := exchanged_displacement L a b s j i (-δ) hneg
      (by rw [h₂]; exact h₁.1) (by rw [h₂]; exact lt_of_le_of_lt h₁.2 hm)
    rw [hsame,h₂] at h
    exact h
  have hrest (k : I) (ki : k ≠ i) (kj : k ≠ j) :
      displacement L a b s' k = displacement L a b s k := by
    change (b (s (Equiv.swap i j k)) - a k) % L = (b (s k) - a k) % L
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  change admissible L m a b s' ∧ total L a b s' = total L a b s ∧
    squares L a b s' < squares L a b s
  refine ⟨?_,?_,?_⟩
  · intro k
    by_cases ki : k = i
    · subst k
      rw [he₀]
      exact h₀.2
    by_cases kj : k = j
    · subst k
      rw [he₁]
      exact h₁.2
    rw [hrest k ki kj]
    exact ha k
  · have h := sum_two_change i j hij (displacement L a b s)
      (displacement L a b s') hrest
    rw [he₀,he₁,←hd₀,←hd₁,hs,sub_self] at h
    exact sub_eq_zero.mp h
  · have h := sum_two_change i j hij (fun k => displacement L a b s k ^ 2)
      (fun k => displacement L a b s' k ^ 2) (fun k ki kj => by rw [hrest k ki kj])
    change squares L a b s' - squares L a b s = _ at h
    rw [he₀,he₁,←hd₀,←hd₁] at h
    linarith only [h,hq]

/-- The minimizer in the original lexicographic argument cannot have a
cyclic descent. Apply with δ=0 for adjacent representatives and δ=L
for the last-to-first pair. -/
theorem minimum_no_descent (L m : ℤ) (a b : I → ℤ) (s : Equiv.Perm I)
    (hL : 0 < L) (hm : m < L) (ha : admissible L m a b s)
    (hmin : ∀ t : Equiv.Perm I, admissible L m a b t →
      total L a b t = total L a b s → squares L a b s ≤ squares L a b t)
    (i j : I) (hij : i ≠ j) (δ : ℤ) (hδ : δ ≡ 0 [ZMOD L])
    (hx : a i < a j + δ) :
    liftedOutput L a b s i ≤ liftedOutput L a b s j + δ := by
  by_contra! hy
  obtain ⟨had,ht,hq⟩ := swap_descent L m a b s i j hij hL hm ha δ hδ hx hy
  exact (not_lt_of_ge (hmin _ had ht)) hq

/-- A cyclic descent strictly decreases the actual determinant exponent,
including a crossing at the period boundary. The large-weight bound is
only needed later to compare different first costs. -/
theorem nat_cost_lt_of_descent (L m : ℤ) (a b : I → ℤ)
    (W : ℕ) (s : Equiv.Perm I) (i j : I) (hij : i ≠ j)
    (hL : 0 < L) (hm : m < L) (ha : admissible L m a b s)
    (δ : ℤ) (hδ : δ ≡ 0 [ZMOD L]) (hx : a i < a j + δ)
    (hy : liftedOutput L a b s j + δ < liftedOutput L a b s i) :
    FourierMinor.cost (edgeDisplacement L a b) W ((Equiv.swap i j).trans s) <
      FourierMinor.cost (edgeDisplacement L a b) W s := by
  obtain ⟨_,ht,hq⟩ := swap_descent L m a b s i j hij hL hm ha δ hδ hx hy
  have h : (FourierMinor.cost (edgeDisplacement L a b) W ((Equiv.swap i j).trans s) : ℤ) <
      (FourierMinor.cost (edgeDisplacement L a b) W s : ℤ) := by
    rw [nat_cost_cast L hL a b W, nat_cost_cast L hL a b W, ht]
    linarith only [hq]
  exact_mod_cast h

/-- Existence of a minimum of the actual polynomial exponent, and absence
of all lifted descents in that minimum. The remaining uniqueness step
must identify the ordered periodic lists and their integer shifts. -/
theorem exists_minimum_no_descent (L m : ℤ) (a b : I → ℤ) (W : ℕ)
    (hL : 0 < L) (hm : m < L) (s₀ : Equiv.Perm I)
    (ha : admissible L m a b s₀) :
    ∃ s : Equiv.Perm I, admissible L m a b s ∧
      (∀ t : Equiv.Perm I, admissible L m a b t →
        FourierMinor.cost (edgeDisplacement L a b) W s ≤
          FourierMinor.cost (edgeDisplacement L a b) W t) ∧
      ∀ i j : I, i ≠ j → ∀ δ : ℤ, δ ≡ 0 [ZMOD L] →
        a i < a j + δ → liftedOutput L a b s i ≤ liftedOutput L a b s j + δ := by
  classical
  let S : Finset (Equiv.Perm I) := Finset.univ.filter (admissible L m a b)
  have hS : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, ha⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image S
    (FourierMinor.cost (edgeDisplacement L a b) W) hS
  have hsa := (Finset.mem_filter.mp hs).2
  have hle (t : Equiv.Perm I) (ht : admissible L m a b t) :=
    hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
  refine ⟨s,hsa,hle,?_⟩
  intro i j hij δ hδ hx
  by_contra! hy
  obtain ⟨had,_,_⟩ := swap_descent L m a b s i j hij hL hm hsa δ hδ hx hy
  exact (not_lt_of_ge (hle _ had))
    (nat_cost_lt_of_descent L m a b W s i j hij hL hm hsa δ hδ hx hy)

#print axioms swap_descent
#print axioms minimum_no_descent
#print axioms nat_cost_cast
#print axioms nat_cost_lt_of_descent
#print axioms exists_minimum_no_descent
end ResearchVerification.Friedland.RectH2.FourierCyclicSwap
