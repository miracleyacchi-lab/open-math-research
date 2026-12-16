import WidePulse37
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-! A nonzero maximum forces the preceding edge to be missing.
Every later edge must then have exactly one pulse, contradicting
the count on a full turn. -/
namespace RectangularH3.Wide29.Pulse
variable {b c r s i j : ℕ}

theorem grow {u v z : ℂ} (hv : v≠0) (hz : 1<Complex.normSq z)
    (h : u=z*v) : Complex.normSq v<Complex.normSq u := by
  rw [h,Complex.normSq_mul]
  exact lt_mul_of_one_lt_left (Complex.normSq_pos.mpr hv) hz

theorem unequal {u v : ℂ} (hu : u≠0) (h : u=2*v) (h' : u=3*v) : False := by
  have h₀ : ((3:ℂ)-2)*v=0 := by rw [sub_mul,←h,←h',sub_self]
  have h₁ := (mul_eq_zero.mp h₀).resolve_left (by norm_num)
  exact hu (by rw [h,h₁,mul_zero])

theorem descend (hb : 0<b) (hc : 0<c) (hr : r≤b) (hs : s≤c)
    (hv : b*c≤r*c+s*b) (i j : ℕ) (f : ℕ → ℂ)
    (h : ∀ n, mark b r (i+n) → f n=2*f (n+1))
    (h' : ∀ n, mark c s (j+n) → f n=3*f (n+1))
    (hm : Complex.normSq (f 0)≤Complex.normSq (f 1)) : f 1=0 := by
  by_contra h₁
  have h₂ : ¬mark b r i := by
    intro hz
    exact (not_lt_of_ge hm) (grow h₁ (by norm_num) (h 0 hz))
  have h₃ : ¬mark c s j := by
    intro hz
    exact (not_lt_of_ge hm) (grow h₁ (by norm_num) (h' 0 hz))
  have H (n : ℕ) : f (n+1)≠0 ∧
      (i+(n+1))*r/b+(j+(n+1))*s/c=i*r/b+j*s/c+n := by
    induction n with
    | zero =>
      have ix := step hb hr i
      have jx := step hc hs j
      unfold mark at h₂ h₃
      exact ⟨h₁,by rw [Nat.zero_add];omega⟩
    | succ n ih =>
      have hz := abundance hb hc hv i j (n+1+1)
      rw [←Nat.add_assoc i (n+1) 1,←Nat.add_assoc j (n+1) 1] at hz
      have ix := step hb hr (i+(n+1))
      have jx := step hc hs (j+(n+1))
      have U : mark b r (i+(n+1)) ∨ mark c s (j+(n+1)) := by unfold mark;omega
      change f (n+1+1)≠0 ∧ (i+(n+1+1))*r/b+(j+(n+1+1))*s/c=i*r/b+j*s/c+(n+1)
      rw [←Nat.add_assoc i (n+1) 1,←Nat.add_assoc j (n+1) 1]
      rcases U with h₄|h₄
      · have he := h (n+1) h₄
        have h₅ : ¬mark c s (j+(n+1)) := fun w => unequal ih.1 he (h' _ w)
        unfold mark at h₄ h₅
        exact ⟨fun hw => ih.1 (by rw [he,hw,mul_zero]),by omega⟩
      · have he := h' (n+1) h₄
        have h₅ : ¬mark b r (i+(n+1)) := fun w => unequal ih.1 (h _ w) he
        unfold mark at h₄ h₅
        exact ⟨fun hw => ih.1 (by rw [he,hw,mul_zero]),by omega⟩
  have hfull := full_turn hb hc hv i j
  have hend := (H (b*c-1)).2
  rw [Nat.sub_add_cancel (Nat.mul_pos hb hc)] at hend
  have hpos : 0<b*c := Nat.mul_pos hb hc
  omega

#print axioms grow
#print axioms unequal
#print axioms descend
end RectangularH3.Wide29.Pulse
