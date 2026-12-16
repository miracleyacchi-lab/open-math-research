import Mathlib.Algebra.Group.Fin.Basic

namespace RectangularH3.ShortPencil.Steiner

/-- Nontrivial head orders covered by the Skolem and Bose constructions. -/
def AdmissibleHead (t : ℕ) : Prop := 3≤t ∧ (t%6=1 ∨ t%6=3)

theorem admissible_head_iff (t : ℕ) :
    AdmissibleHead t ↔ (∃ n, 0<n ∧ t=6*n+1) ∨ (∃ n, t=6*n+3) := by
  unfold AdmissibleHead
  constructor
  · rintro ⟨h,h₁|h₃⟩
    · exact Or.inl ⟨t/6,by omega,by omega⟩
    · exact Or.inr ⟨t/6,by omega⟩
  · rintro (⟨n,hn,rfl⟩|⟨n,rfl⟩) <;> omega

def boseHead (T : ℕ) := 6*((T-3)/6)+3

def skolemHead (T : ℕ) := 6*((T-1)/6)+1

/-- Largest head among all nontrivial admissible orders at most T, with
value 0 when none exist. This is constant size and no search is involved. -/
def optimalHead (T : ℕ) : ℕ :=
  if 3≤T then max (boseHead T) (if 7≤T then skolemHead T else 0) else 0

theorem optimal_head_le (T : ℕ) : optimalHead T≤T := by
  unfold optimalHead boseHead skolemHead
  split_ifs <;> omega

theorem optimal_head_admissible {T : ℕ} (h : 3≤T) : AdmissibleHead (optimalHead T) := by
  rw [optimalHead,if_pos h]
  unfold AdmissibleHead boseHead skolemHead
  split_ifs <;> omega

theorem le_optimal_head {t T : ℕ} (h : AdmissibleHead t) (hle : t≤T) : t≤optimalHead T := by
  have h₀ : 3≤T := h.1.trans hle
  rw [optimalHead,if_pos h₀]
  unfold AdmissibleHead at h
  unfold boseHead skolemHead
  split_ifs <;> omega

/-- Solve the affine budget precisely, for both classes simultaneously. -/
theorem optimal_budget {T B R L : ℕ} :
    (3≤T ∧ B≤R+optimalHead T*L) ↔ ∃ t≤T, AdmissibleHead t ∧ B≤R+t*L := by
  constructor
  · rintro ⟨hT,h⟩
    exact ⟨_,optimal_head_le T,optimal_head_admissible hT,h⟩
  · rintro ⟨t,ht,hg,h⟩
    exact ⟨hg.1.trans ht,h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_optimal_head hg ht)) _)⟩

#print axioms optimal_budget
end RectangularH3.ShortPencil.Steiner
