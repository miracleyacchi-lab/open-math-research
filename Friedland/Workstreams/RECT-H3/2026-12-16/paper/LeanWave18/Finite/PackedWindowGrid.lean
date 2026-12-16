import PackedLabelsGrid

namespace RectangularH3.QuotientBinary
open Binary (bit val accum checked checkRange)
open FastBinary (Tree)

def windowProduct (D : Reduced) (W a b c r q off n : ℕ) :=
  accum (fun t => spread W D.d.z n (t*c+off) * labelBlock D a b q t) r

def windowTarget (W c q off n : ℕ) :=
  spread (W+1) (2^n-1) n 0 * 2^(q*c+off)

def windowCheck (D : Reduced) (W a b c r q off n : ℕ) : Bool :=
  (windowProduct D W a b c r q off n == windowTarget W c q off n) &&
  checkRange (fun k => digit (windowTarget W c q off n) W k == 2^(q*c+(off+k))) n

theorem window_sound {D : Reduced} {W a b c r q off n k : ℕ}
    (hb : checksBounds D.d W a b r=true)
    (h : windowCheck D W a b c r q off n=true) (hk : k<n) :
    labelsOut D a b c r q (off+k) = 2^(q*c+(off+k)) := by
  unfold windowCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have he : windowProduct D W a b c r q off n = windowTarget W c q off n := eq_of_beq h1
  have hh : labelsOut D a b c r q (off+k) = digit (windowProduct D W a b c r q off n) W k := by
    rw [windowProduct,digit_accum]
    unfold labelsOut
    apply accum_eq
    intro t ht
    rw [digit_spread_mul (labelsBound (q:=q) hb ht) hk]
    simp only [Binary.coeff, Nat.add_assoc]
    by_cases hbit : D.d.z.testBit (t*c+(off+k)) = true <;> simp [hbit]
  rw [hh,he]
  exact eq_of_beq (checked h2 k hk)

theorem grid_of_label_output {D : Reduced} {X Y : Tree} {a b c e r : ℕ}
    (hpos : 0 < a*b*c) (ho : checkOld D.d a b e r=true)
    (hx : labelsCheck D.d.x X a r=true) (hy : labelsCheck D.d.y Y b r=true)
    (hp : ∀ q < e, labelsRow D X Y a b q=true)
    (hf : ∀ q < e, ∀ k < c, labelsOut D a b c r q k = 2^(q*c+k)) :
    GridSpan a b c r := by
  apply quotient_grid hpos ho
  unfold checkProj
  apply FastBinary.checkRange_complete
  intro q hq
  apply FastBinary.checkRange_complete
  intro k hk
  apply beq_iff_eq.mpr
  have he (l : Nat) := (bit_labels (c:=c) hx hy hp ⟨q,hq⟩ ⟨k,hk⟩ l).symm.trans
    (congrArg (fun v => bit v l) (hf q hq k hk))
  apply Nat.eq_of_testBit_eq
  intro l
  have hh := he l
  unfold bit val at hh
  generalize h₁ : (projRow D.d a b c r q k).testBit l = p at hh ⊢
  generalize h₂ : (2^(q*c+k)).testBit l = u at hh ⊢
  cases p <;> cases u <;> first | rfl | contradiction
#print axioms window_sound
#print axioms grid_of_label_output
end RectangularH3.QuotientBinary
