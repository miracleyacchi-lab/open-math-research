import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace RectangularH3.V21Windows

structure Rect where
  b₀ : ℕ
  b₁ : ℕ
  t₀ : ℕ
  t₁ : ℕ

/-- Use the exact diagonal, not truncated subtraction at a smaller a+b. -/
def OnRect (a : ℕ) (R : Rect) (b t : ℕ) : Prop :=
  R.b₀ ≤ b ∧ b ≤ R.b₁ ∧ R.t₀ ≤ t ∧ t ≤ R.t₁ ∧ t+8 ≤ a+b

def Rect.isEmpty (a : ℕ) (R : Rect) : Bool :=
  decide (R.b₁ < R.b₀ ∨ R.t₁ < R.t₀ ∨ a+R.b₁ < R.t₀+8)

def Rect.left (R : Rect) (m : ℕ) : Rect := {R with b₁ := min R.b₁ m}
def Rect.right (R : Rect) (m : ℕ) : Rect := {R with b₀ := max R.b₀ (m+1)}
def Rect.down (R : Rect) (m : ℕ) : Rect := {R with t₁ := min R.t₁ m}
def Rect.up (R : Rect) (m : ℕ) : Rect := {R with t₀ := max R.t₀ (m+1)}

inductive CentralCert where
  | empty
  | leaf (gate : ℕ)
  | byB (m : ℕ) (lo hi : CentralCert)
  | byT (m : ℕ) (lo hi : CentralCert)

def checkCentral (test : ℕ → Rect → ℕ → Bool) (a : ℕ) (R : Rect) : CentralCert → Bool
  | .empty => R.isEmpty a
  | .leaf gate => test a R gate
  | .byB m lo hi => checkCentral test a (R.left m) lo && checkCentral test a (R.right m) hi
  | .byT m lo hi => checkCentral test a (R.down m) lo && checkCentral test a (R.up m) hi

/-- A checked tree covers the full input rectangle after clipping to the
diagonal. Gate soundness is an explicit geometry obligation, separate from
the proof that the split tree cannot silently omit a point. -/
theorem checkCentral_sound2320 (test : ℕ → Rect → ℕ → Bool)
    (S Goal : ℕ → ℕ → ℕ → Prop)
    (hleaf : ∀ a R g, test a R g = true → ∀ b t, OnRect a R b t → S a b t → Goal a b t)
    (a : ℕ) (tree : CentralCert) (R : Rect) (h : checkCentral test a R tree = true) :
    ∀ b t, OnRect a R b t → S a b t → Goal a b t := by
  induction tree generalizing R with
  | empty =>
      intro b t hb _
      simp only [checkCentral, Rect.isEmpty, decide_eq_true_eq] at h
      rcases hb with ⟨hb₀,hb₁,ht₀,ht₁,hdiag⟩
      omega
  | leaf g => exact hleaf _ _ g h
  | byB m lo hi ihlo ihhi =>
      have hh := Bool.and_eq_true_iff.mp h
      intro b t hb hs
      rcases hb with ⟨hb₀,hb₁,ht₀,ht₁,hdiag⟩
      by_cases hm : b ≤ m
      · exact ihlo (R.left m) hh.1 b t ⟨hb₀, le_min hb₁ hm, ht₀, ht₁, hdiag⟩ hs
      · exact ihhi (R.right m) hh.2 b t ⟨max_le hb₀ (by omega), hb₁, ht₀, ht₁, hdiag⟩ hs
  | byT m lo hi ihlo ihhi =>
      have hh := Bool.and_eq_true_iff.mp h
      intro b t hb hs
      rcases hb with ⟨hb₀,hb₁,ht₀,ht₁,hdiag⟩
      by_cases hm : t ≤ m
      · exact ihlo (R.down m) hh.1 b t ⟨hb₀, hb₁, ht₀, le_min ht₁ hm, hdiag⟩ hs
      · exact ihhi (R.up m) hh.2 b t ⟨hb₀, hb₁, max_le ht₀ (by omega), ht₁, hdiag⟩ hs

#print axioms checkCentral_sound2320

end RectangularH3.V21Windows
