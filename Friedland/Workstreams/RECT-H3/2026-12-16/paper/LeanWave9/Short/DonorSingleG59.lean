import DonorEtaG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {a b c r : ℕ}
theorem chosen_ratio (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true)
    (i l j : Fin a) (s : Inc r e i) (hj : e s.val.1 (!s.val.2)=j) (hl : j ≠ l) :
    transverse l (chosenQ e h i s) = (slope j-slope l)/(slope j-slope i) := by
  have hi := s.property
  have hi₀ := chosenQ_correct e h i s i
  have hj₀ := chosenQ_correct e h i s j
  have hn : j ≠ i := by
    cases he : s.val.2
    · simp only [he,Bool.not_false] at hj
      simp only [he] at hi
      exact fun hh => h s.val.1 (hi.trans (hj.trans hh).symm)
    · simp only [he,Bool.not_true] at hj
      simp only [he] at hi
      exact fun hh => h s.val.1 ((hj.trans hh).trans hi.symm)
  apply actual_eta_ratio i j l hn hl
  · cases he : s.val.2
    · simp only [he,Bool.not_false] at hj
      simp only [he] at hi
      simpa [xG,hi,hj,hn] using hi₀
    · simp only [he,Bool.not_true] at hj
      simp only [he] at hi
      simpa [xG,hi,hj,hn] using hi₀
  · cases he : s.val.2
    · simp only [he,Bool.not_false] at hj
      simp only [he] at hi
      simpa [xG,hi,hj,hn,Ne.symm hn] using hj₀
    · simp only [he,Bool.not_true] at hj
      simp only [he] at hi
      simpa [xG,hi,hj,hn,Ne.symm hn] using hj₀

/-- The actual donor relation recovers a row supported at its single
assigned recipient, not merely a limiting abstract crossed vector. -/
theorem donor_single_eta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i k l j : Fin a)
    (hk : k ≠ i) (s₀ : Inc r e i) (hj : e s₀.val.1 (!s₀.val.2) = j) (hl : j ≠ l)
    (hR : R s₀.val.1 = some l) (hrest : ∀ s : Inc r e i, s ≠ s₀ → R s.val.1 = none)
    (u : Diff i k → ℂ) (A B : Inc r e i → ℂ)
    (hY : (∑ j : Diff i k, u j • dd (yNew p) i j.val k) =
      ∑ s, A s • yOld p s.val.1)
    (hZ : (∑ j : Diff i k, u j • dd (zNew p) i j.val k) =
      ∑ s, B s • zOld p s.val.1) (η : ℂ) :
    let α := (slope j-slope l)/(slope j-slope i)
    η • support l (strip ((A s₀*α) • yOld p s₀.val.1) ((B s₀*α) • zOld p s₀.val.1))
      ∈ qEta e R η p := by
  classical
  let α := (slope j-slope l)/(slope j-slope i)
  have hh := donor_eta_relation e R p h i k hk u A B hY hZ η
  have heY : (∑ s, A s • penY e R p h i s) =
      support l (strip ((A s₀*α) • yOld p s₀.val.1) 0) := by
    rw [Fintype.sum_eq_single s₀]
    · funext k q
      by_cases hl : k=l
      · subst k
        rcases q with ⟨_,_⟩ | ⟨_,f⟩ | ⟨f,_⟩ <;>
          simp [penY,support,hR,strip,chosen_ratio e h i l j s₀ hj ‹j ≠ l›,α,mul_assoc]
      · simp [penY,hR,support,hl,Ne.symm hl]
    · intro s hs
      have hz : penY e R p h i s = 0 := by funext k; simp [penY,hrest s hs]
      rw [hz,smul_zero]
  have heZ : (∑ s, B s • penZ e R p h i s) =
      support l (strip 0 ((B s₀*α) • zOld p s₀.val.1)) := by
    rw [Fintype.sum_eq_single s₀]
    · funext k q
      by_cases hl : k=l
      · subst k
        rcases q with ⟨_,_⟩ | ⟨_,f⟩ | ⟨f,_⟩ <;>
          simp [penZ,support,hR,strip,chosen_ratio e h i l j s₀ hj ‹j ≠ l›,α,mul_assoc]
      · simp [penZ,hR,support,hl,Ne.symm hl]
    · intro s hs
      have hz : penZ e R p h i s = 0 := by funext k; simp [penZ,hrest s hs]
      rw [hz,smul_zero]
  rw [heY,heZ] at hh
  have hsum : support l (strip ((A s₀*α) • yOld p s₀.val.1) 0) +
      support l (strip 0 ((B s₀*α) • zOld p s₀.val.1)) =
      support l (strip ((A s₀*α) • yOld p s₀.val.1) ((B s₀*α) • zOld p s₀.val.1)) := by
    funext k q
    by_cases hl : k=l <;> rcases q with ⟨_,_⟩ | ⟨_,f⟩ | ⟨f,_⟩ <;> simp [support,hl,strip]
  rwa [hsum] at hh

#print axioms donor_single_eta
end
end RectangularH3.G59
