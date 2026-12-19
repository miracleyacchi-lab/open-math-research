import ProjectiveCyclic

/-! The three projective capacity cuts are sufficient, integrally. -/
namespace RectangularH3.Projective
noncomputable section

/-- Choose an exact integral total under separate column caps. -/
theorem exact_quota {n : ℕ} (cap : Fin n → ℕ) (b : ℕ) (hb : b ≤ ∑ j, cap j) :
    ∃ q : Fin n → ℕ, (∀ j, q j ≤ cap j) ∧ ∑ j, q j = b := by
  induction n generalizing b with
  | zero =>
    have hb' : b = 0 := by simpa using hb
    exact ⟨cap,fun _ => le_rfl,by simp [hb']⟩
  | succ n ih =>
    let q0 := min b (cap 0)
    have hq : b-q0 ≤ ∑ j : Fin n, cap j.succ := by
      rw [Fin.sum_univ_succ] at hb
      dsimp [q0]
      omega
    obtain ⟨q,hq,he⟩ := ih (fun j => cap j.succ) (b-q0) hq
    refine ⟨Fin.cases q0 q,?_,?_⟩
    · intro j
      cases j using Fin.cases
      · exact min_le_right _ _
      · exact hq _
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero,Fin.cases_succ,he]
      exact add_tsub_cancel_of_le (min_le_left _ _)

/-- Two-type quota allocation. The first demand is paid from the slots
private to the first type before using any shared capacity. -/
theorem two_quotas {n : ℕ} (X Y C : Fin n → ℕ) (a b : ℕ)
    (hx : ∀ j, X j ≤ C j) (hy : ∀ j, Y j ≤ C j) (hxy : ∀ j, C j ≤ X j+Y j)
    (hA : a ≤ ∑ j, X j) (hB : b ≤ ∑ j, Y j) (hAB : a+b ≤ ∑ j, C j) :
    ∃ p u : Fin n → ℕ, (∀ j, p j ≤ X j ∧ u j ≤ Y j ∧ p j+u j ≤ C j) ∧
      (∑ j,p j)=a ∧ (∑ j,u j)=b := by
  let P : Fin n → ℕ := fun j => C j - Y j
  have hP (j) : P j ≤ X j := by have := hxy j; dsimp [P]; omega
  have hsum : (∑ j, P j)+(∑ j, Y j) = ∑ j,C j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hy j))
  by_cases hs : a ≤ ∑ j,P j
  · obtain ⟨p,hp,hps⟩ := exact_quota P a hs
    obtain ⟨u,hu,hus⟩ := exact_quota Y b hB
    refine ⟨p,u,?_,hps,hus⟩
    intro j
    refine ⟨(hp j).trans (hP j),hu j,?_⟩
    have ht := Nat.add_le_add (hp j) (hu j)
    rwa [show P j + Y j = C j from Nat.sub_add_cancel (hy j)] at ht
  · have hdiff : a-(∑ j,P j) ≤ ∑ j, (X j-P j) := by
      rw [Finset.sum_tsub_distrib _ (fun j _ => hP j)]
      omega
    obtain ⟨t,ht,hts⟩ := exact_quota (fun j => X j-P j) _ hdiff
    let p : Fin n → ℕ := fun j => P j+t j
    have hp (j) : p j ≤ X j := by
      have hh := hP j
      have hh' := ht j
      dsimp [p]
      omega
    have hps : ∑ j,p j = a := by
      unfold p
      rw [Finset.sum_add_distrib,hts]
      omega
    have hu0 : b ≤ ∑ j, (C j-p j) := by
      rw [Finset.sum_tsub_distrib _ (fun j _ => (hp j).trans (hx j)),hps]
      omega
    obtain ⟨u,hu,hus⟩ := exact_quota (fun j => C j-p j) b hu0
    refine ⟨p,u,?_,hps,hus⟩
    intro j
    refine ⟨hp j,?_,?_⟩
    · have hh := hy j
      have hh' := hu j
      dsimp [P,p] at hh'
      omega
    · have hh := (hp j).trans (hx j)
      have hh' := hu j
      omega

/-- (P)'s local cut δ≤min(q,k−1)+(a−k), including q=k−1 and d=2. -/
theorem delta_cut {a k q d δ : ℕ} (hk : 1 ≤ k) (ha : k ≤ a) (hd : 2 ≤ d)
    (hδ : δ+(k-q)*(d-1)+1 ≤ a) : δ ≤ min q (k-1)+(a-k) := by
  by_cases hq : q ≤ k-1
  · have h : k-q ≤ (k-q)*(d-1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k-q) (show 1≤d-1 by omega)
    rw [min_eq_left hq]
    omega
  · rw [min_eq_right (by omega)]
    omega

/-- Numeric capacities and the three summed inequalities in PROJECTIVE_RECORD.
No max-flow decision procedure is needed. -/
theorem projective_quotas {n a k d : ℕ} (q δ : Fin n → ℕ)
    (hk : 1 ≤ k) (ha : k ≤ a) (hd : 2 ≤ d)
    (hδ : ∀ j, δ j+(k-q j)*(d-1)+1 ≤ a)
    (h₁ : (k-1)^2 ≤ ∑ j, min (δ j) (min (q j) (k-1)))
    (h₂ : (k-1)*d*(a-k) ≤ ∑ j, min (δ j) (a-k))
    (h₃ : (k-1)^2+(k-1)*d*(a-k) ≤ ∑ j, δ j) :
    ∃ p u : Fin n → ℕ,
      (∀ j, p j ≤ min (q j) (k-1) ∧ u j ≤ a-k ∧ p j+u j ≤ δ j) ∧
      (∑ j,p j)=(k-1)^2 ∧ (∑ j,u j)=(k-1)*d*(a-k) := by
  let X := fun j => min (δ j) (min (q j) (k-1))
  let Y := fun j => min (δ j) (a-k)
  have hcut (j) : δ j ≤ X j + Y j := by
    have hh := delta_cut hk ha hd (hδ j)
    dsimp [X,Y]
    omega
  obtain ⟨p,u,h,ha,hb⟩ := two_quotas X Y δ _ _ (fun _ => min_le_left _ _)
    (fun _ => min_le_left _ _) hcut h₁ h₂ h₃
  exact ⟨p,u,fun j => ⟨(h j).1.trans (min_le_right _ _),
    (h j).2.1.trans (min_le_right _ _),(h j).2.2⟩,ha,hb⟩

#print axioms projective_quotas
end
end RectangularH3.Projective
