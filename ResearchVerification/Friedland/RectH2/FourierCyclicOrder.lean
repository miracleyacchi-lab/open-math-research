import ResearchVerification.Friedland.RectH2.FourierCyclicSwap

/-! Finite-representative implementation of cdf0c916 §2's ordered
periodic shift uniqueness. No new rank or geometric assumption. -/
namespace ResearchVerification.Friedland.RectH2.FourierCyclicOrder
open scoped BigOperators
open FourierCyclicSwap

private theorem gap_of_same_residue (L x y : ℤ) (hL : 0 < L)
    (hmod : x % L = y % L) (hxy : y < x) : L ≤ x - y := by
  by_contra! hlt
  have h : x ≡ y [ZMOD L] := hmod
  have hz := h.sub_right y
  rw [sub_self] at hz
  have he := hz.eq
  rw [Int.emod_eq_of_lt (show 0 ≤ x - y by omega) hlt] at he
  have hzero : (0 : ℤ) % L = 0 := Int.emod_eq_of_lt (le_refl 0) hL
  rw [hzero] at he
  omega

/-- Two increasing periodic matchings use the same lifted output window
if their total displacement is the same. This is the finite form of
'sum determines the integer shift', avoiding infinite-list transports. -/
theorem same_window {I : Type*} [Fintype I] (L : ℤ) (hL : 0 < L)
    (f g : I → ℤ) (hmod : ∀ i, f i % L = g i % L)
    (hf : ∀ i j, f i < f j + L) (hg : ∀ i j, g i < g j + L)
    (hs : ∑ i, f i = ∑ i, g i) : f = g := by
  classical
  have aux (u v : I → ℤ) (huv : ∀ i, u i % L = v i % L)
      (hu : ∀ i j, u i < u j + L) (hv : ∀ i j, v i < v j + L)
      (hsum : ∑ i, u i = ∑ i, v i) : ∀ i, u i ≤ v i := by
    intro i
    by_contra! hi
    have hle : ∀ j, v j ≤ u j := by
      intro j
      by_contra! hj
      have hp := gap_of_same_residue L (u i) (v i) hL (huv i) hi
      have hq := gap_of_same_residue L (v j) (u j) hL (huv j).symm hj
      linarith only [hp, hq, hu i j, hv j i]
    have hlt : (∑ j, v j) < ∑ j, u j :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩
    exact (ne_of_lt hlt) hsum.symm
  funext i
  exact le_antisymm (aux f g hmod hf hg hs i)
    (aux g f (fun j => (hmod j).symm) hg hf hs.symm i)

/-- Sorted finite enumerations of the same set coincide. The strong
induction is on a finite index, not on a new research parameter. -/
private theorem ordered_same_range {k : ℕ} (f g : Fin k → ℤ)
    (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ i, ∃ j, g j = f i) (hgf : ∀ i, ∃ j, f j = g i) : f = g := by
  have h : ∀ n : ℕ, ∀ i : Fin k, i.val = n → f i = g i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      apply le_antisymm
      · by_contra! hlt
        obtain ⟨j,hj⟩ := hgf i
        have hji : j < i := by
          by_contra! hh
          have hh' := hf.monotone hh
          omega
        have hjv : j.val < n := by rw [← hi]; exact hji
        have he := ih j.val hjv j rfl
        have hcontra := hg hji
        omega
      · by_contra! hlt
        obtain ⟨j,hj⟩ := hfg i
        have hji : j < i := by
          by_contra! hh
          have hh' := hg.monotone hh
          omega
        have hjv : j.val < n := by rw [← hi]; exact hji
        have he := ih j.val hjv j rfl
        have hcontra := hf hji
        omega
  funext i
  exact h i.val i rfl

variable {k : ℕ}

private theorem output_mod (L : ℤ) (a b : Fin k → ℤ)
    (s : Equiv.Perm (Fin k)) (i : Fin k) :
    liftedOutput L a b s i % L = b (s i) % L := by
  change (a i + (b (s i) - a i) % L) % L = _
  calc
    _ = (a i % L + ((b (s i) - a i) % L) % L) % L := Int.add_emod _ _ _
    _ = (a i % L + (b (s i) - a i) % L) % L := by rw [Int.emod_emod]
    _ = (a i + (b (s i) - a i)) % L := (Int.add_emod _ _ _).symm
    _ = _ := by rw [show a i + (b (s i) - a i) = b (s i) by ring]

/-- The absence of a cyclic descent includes the last-to-first boundary. -/
def NoDescent (L : ℤ) (a b : Fin k → ℤ) (s : Equiv.Perm (Fin k)) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∀ δ : ℤ, δ ≡ 0 [ZMOD L] →
    a i < a j + δ → liftedOutput L a b s i ≤ liftedOutput L a b s j + δ

private theorem output_injective (L : ℤ) (a b : Fin k → ℤ)
    (hb : Function.Injective (fun i => b i % L))
    (s : Equiv.Perm (Fin k)) : Function.Injective (liftedOutput L a b s) := by
  intro i j h
  apply s.injective
  apply hb
  change b (s i) % L = b (s j) % L
  calc
    _ = liftedOutput L a b s i % L := (output_mod L a b s i).symm
    _ = liftedOutput L a b s j % L := congrArg (fun z : ℤ => z % L) h
    _ = _ := output_mod L a b s j

private theorem output_spread (L : ℤ) (hL : 0 < L) (a b : Fin k → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < L)
    (hb : Function.Injective (fun i => b i % L))
    (s : Equiv.Perm (Fin k)) (hn : NoDescent L a b s) (i j : Fin k) :
    liftedOutput L a b s i < liftedOutput L a b s j + L := by
  by_cases hij : i = j
  · subst j
    linarith
  have h := hn i j hij L (by simp [Int.ModEq]) (by linarith [ (ha i).2, (ha j).1])
  apply lt_of_le_of_ne h
  intro he
  have hm := congrArg (fun x : ℤ => x % L) he
  have hj : (liftedOutput L a b s j + L) % L = liftedOutput L a b s j % L := by
    rw [Int.add_emod]
    simp
  rw [hj, output_mod L a b s i, output_mod L a b s j] at hm
  exact hij (s.injective (hb hm))

private theorem output_strictMono (L : ℤ) (a b : Fin k → ℤ)
    (ha : StrictMono a) (hb : Function.Injective (fun i => b i % L))
    (s : Equiv.Perm (Fin k)) (hn : NoDescent L a b s) :
    StrictMono (liftedOutput L a b s) := by
  intro i j hij
  have h := hn i j (ne_of_lt hij) 0 (by rfl) (by simpa using ha hij)
  rw [add_zero] at h
  exact lt_of_le_of_ne h (fun he => (ne_of_lt hij) (output_injective L a b hb s he))

/-- The precise missing uniqueness implication for two finite cyclic
matchings that have survived the original uncrossing step. -/
theorem equal_total_noDescent (L : ℤ) (hL : 0 < L) (a b : Fin k → ℤ)
    (ha : StrictMono a) (haRange : ∀ i, 0 ≤ a i ∧ a i < L)
    (hb : Function.Injective (fun i => b i % L))
    (s t : Equiv.Perm (Fin k)) (hs : NoDescent L a b s) (ht : NoDescent L a b t)
    (he : total L a b s = total L a b t) : s = t := by
  let f : Fin k → ℤ := fun j => liftedOutput L a b s (s.symm j)
  let g : Fin k → ℤ := fun j => liftedOutput L a b t (t.symm j)
  have hsum (p : Equiv.Perm (Fin k)) :
      (∑ j, liftedOutput L a b p (p.symm j)) = (∑ j, a j) + total L a b p := by
    rw [p.symm.bijective.sum_comp]
    unfold liftedOutput total
    rw [Finset.sum_add_distrib]
  have hfg : f = g := same_window L hL f g
    (fun j => by dsimp [f,g]; rw [output_mod, output_mod]; simp)
    (fun i j => output_spread L hL a b haRange hb s hs (s.symm i) (s.symm j))
    (fun i j => output_spread L hL a b haRange hb t ht (t.symm i) (t.symm j))
    (by dsimp [f,g]; rw [hsum s, hsum t, he])
  have hrange (i : Fin k) : liftedOutput L a b t (t.symm (s i)) = liftedOutput L a b s i := by
    have h := congrFun hfg (s i)
    simpa [f,g] using h.symm
  have hrange' (i : Fin k) : liftedOutput L a b s (s.symm (t i)) = liftedOutput L a b t i := by
    have h := congrFun hfg (t i)
    simpa [f,g] using h
  have hsort := ordered_same_range _ _ (output_strictMono L a b ha hb s hs)
    (output_strictMono L a b ha hb t ht)
    (fun i => ⟨t.symm (s i), hrange i⟩) (fun i => ⟨s.symm (t i), hrange' i⟩)
  apply Equiv.ext
  intro i
  apply hb
  change b (s i) % L = b (t i) % L
  calc
    _ = liftedOutput L a b s i % L := (output_mod L a b s i).symm
    _ = liftedOutput L a b t i % L := congrArg (fun z : ℤ => z % L) (congrFun hsort i)
    _ = _ := output_mod L a b t i

private theorem squares_bounds (L m : ℤ) (hL : 0 < L) (hm : 0 ≤ m)
    (a b : Fin k → ℤ) (s : Equiv.Perm (Fin k)) (hs : admissible L m a b s) :
    0 ≤ squares L a b s ∧ squares L a b s ≤ (k : ℤ) * m^2 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg (displacement L a b s i))
  · unfold squares
    calc
      _ ≤ ∑ _i : Fin k, m^2 := by
        apply Finset.sum_le_sum
        intro i _
        have h0 : 0 ≤ displacement L a b s i := Int.emod_nonneg _ (ne_of_gt hL)
        have hp := mul_nonneg (sub_nonneg.mpr (hs i)) (add_nonneg hm h0)
        nlinarith only [hp]
      _ = _ := by simp

private theorem equal_weighted_total (L m : ℤ) (hL : 0 < L) (hm : 0 ≤ m)
    (a b : Fin k → ℤ) (W : ℕ) (hW : (k : ℤ) * m^2 < (W : ℤ))
    (s t : Equiv.Perm (Fin k)) (hs : admissible L m a b s) (ht : admissible L m a b t)
    (he : FourierMinor.cost (edgeDisplacement L a b) W s =
      FourierMinor.cost (edgeDisplacement L a b) W t) : total L a b s = total L a b t := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) he
  rw [nat_cost_cast L hL a b W, nat_cost_cast L hL a b W] at h
  obtain ⟨hs0,hs1⟩ := squares_bounds L m hL hm a b s hs
  obtain ⟨ht0,ht1⟩ := squares_bounds L m hL hm a b t ht
  rcases lt_trichotomy (total L a b s) (total L a b t) with hlt | hEq | hgt
  · have hh := FourierUncrossing.weighted_cost_lt _ _ _ _ _ _ hW hs0 hs1 ht0 (Or.inl hlt)
    exact ((ne_of_lt hh) h).elim
  · exact hEq
  · have hh := FourierUncrossing.weighted_cost_lt _ _ _ _ _ _ hW ht0 ht1 hs0 (Or.inl hgt)
    exact ((ne_of_lt hh) h.symm).elim

/-- The original finite minimization now has a unique minimizer, not
merely one with no descent. Its natural cost is the determinant degree. -/
theorem unique_minimum (L m : ℤ) (hL : 0 < L) (hm0 : 0 ≤ m) (hm : m < L)
    (a b : Fin k → ℤ) (ha : StrictMono a) (haRange : ∀ i, 0 ≤ a i ∧ a i < L)
    (hb : Function.Injective (fun i => b i % L))
    (W : ℕ) (hW : (k : ℤ) * m^2 < (W : ℤ))
    (s₀ : Equiv.Perm (Fin k)) (hs₀ : admissible L m a b s₀) :
    ∃ s : Equiv.Perm (Fin k), admissible L m a b s ∧
      ∀ t : Equiv.Perm (Fin k), t ≠ s → admissible L m a b t →
        FourierMinor.cost (edgeDisplacement L a b) W s <
          FourierMinor.cost (edgeDisplacement L a b) W t := by
  obtain ⟨s,hs,hmin,hord⟩ := exists_minimum_no_descent L m a b W hL hm s₀ hs₀
  refine ⟨s,hs,?_⟩
  intro t hne ht
  apply lt_of_le_of_ne (hmin t ht)
  intro he
  have hto : NoDescent L a b t := by
    intro i j hij δ hδ hx
    by_contra! hy
    obtain ⟨had,_,_⟩ := swap_descent L m a b t i j hij hL hm ht δ hδ hx hy
    have hlt := nat_cost_lt_of_descent L m a b W t i j hij hL hm ht δ hδ hx hy
    have hle := hmin ((Equiv.swap i j).trans t) had
    rw [he] at hle
    exact (not_lt_of_ge hle) hlt
  have htEq := equal_weighted_total L m hL hm0 a b W hW s t hs ht he
  exact hne (equal_total_noDescent L hL a b ha haRange hb s t hord hto htEq).symm

/-- Local matched-minor statement of cdf0c916 §2. Hall existence and
Fourier basis conversion are separate original obligations. -/
theorem band_det_ne_zero (L m : ℤ) (hL : 0 < L) (hm0 : 0 ≤ m) (hm : m < L)
    (a b : Fin k → ℤ) (ha : StrictMono a) (haRange : ∀ i, 0 ≤ a i ∧ a i < L)
    (hb : Function.Injective (fun i => b i % L))
    (W : ℕ) (hW : (k : ℤ) * m^2 < (W : ℤ))
    (s₀ : Equiv.Perm (Fin k)) (hs₀ : admissible L m a b s₀) :
    (FourierMinor.band (fun i j => (b i - a j) % L ≤ m)
      (edgeDisplacement L a b) W).det ≠ 0 := by
  obtain ⟨s,hs,hmin⟩ := unique_minimum L m hL hm0 hm a b ha haRange hb W hW s₀ hs₀
  exact FourierMinor.det_ne_zero_of_unique_min _ _ _ s hs hmin

#print axioms same_window
#print axioms equal_total_noDescent
#print axioms unique_minimum
#print axioms band_det_ne_zero
end ResearchVerification.Friedland.RectH2.FourierCyclicOrder
