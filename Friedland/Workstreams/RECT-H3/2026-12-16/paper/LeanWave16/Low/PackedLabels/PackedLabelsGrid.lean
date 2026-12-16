import PackedLabels

/-!
The two integer accumulations are independent: X/Y transposes run
over labels; the packed product uses disjoint blocks of third-axis
coordinates. Every input transpose is checked and the digit bound
rules out all cross-coordinate carries.
-/
namespace RectangularH3.QuotientBinary
open Binary (bit val accum coeff checked checkRange)
open FastBinary (Tree)

theorem labelsBound {D : Reduced} {W a b r q t : ℕ}
    (h : checksBounds D.d W a b r = true) (ht : t < r) :
    labelBlock D a b q t < 2^W := by
  unfold checksBounds at h
  have hk := checked h t ht
  rw [Bool.and_eq_true] at hk
  unfold labelBlock
  apply Nat.xor_lt_two_pow <;> apply accum_bound
  · intro i hi
    split
    · exact of_decide_eq_true (checked hk.1 i hi)
    · exact Nat.two_pow_pos _
  · intro j hj
    split
    · exact of_decide_eq_true (checked hk.2 j hj)
    · exact Nat.two_pow_pos _

def labelsProduct (d : Reduced) (W a b c r q : ℕ) := accum
  (fun t => spread W d.d.z c (t*c) * labelBlock d a b q t) r

def labelsProductCheck (d : Reduced) (W a b c r q : ℕ) : Bool :=
  (labelsProduct d W a b c r q == packedTarget W c q) &&
  checkRange (fun k => digit (packedTarget W c q) W k == 2^(q*c+k)) c

theorem labelsProduct_sound {d : Reduced} {W a b c r q k : ℕ}
    (hb : checksBounds d.d W a b r=true)
    (h : labelsProductCheck d W a b c r q=true) (hk : k<c) :
    labelsOut d a b c r q k = 2^(q*c+k) := by
  unfold labelsProductCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have he : labelsProduct d W a b c r q=packedTarget W c q := eq_of_beq h1
  have hr : labelsOut d a b c r q k = digit (labelsProduct d W a b c r q) W k := by
    rw [labelsProduct,digit_accum]
    unfold labelsOut
    apply accum_eq
    intro t ht
    exact (digit_spread_mul (labelsBound hb ht) hk).symm
  rw [hr,he]
  exact eq_of_beq (checked h2 k hk)

theorem labels_grid {D : Reduced} {X Y : Tree} {a b c e r : ℕ}
    (hpos : 0 < a*b*c) (ho : checkOld D.d a b e r=true)
    (hx : labelsCheck D.d.x X a r=true) (hy : labelsCheck D.d.y Y b r=true)
    (hp : ∀ q < e, labelsRow D X Y a b q=true)
    (hc : checksBounds D.d (e*c) a b r=true)
    (hf : ∀ q < e, labelsProductCheck D (e*c) a b c r q=true) :
    GridSpan a b c r := by
  apply quotient_grid hpos ho
  unfold checkProj
  apply FastBinary.checkRange_complete
  intro q hq
  apply FastBinary.checkRange_complete
  intro k hk
  apply beq_iff_eq.mpr
  have he (l : Nat) := (bit_labels (c:=c) hx hy hp ⟨q,hq⟩ ⟨k,hk⟩ l).symm.trans
    (congrArg (fun v => bit v l) (labelsProduct_sound hc (hf q hq) hk))
  apply Nat.eq_of_testBit_eq
  intro l
  have hh := he l
  unfold bit val at hh
  generalize h₁ : (projRow D.d a b c r q k).testBit l = p at hh ⊢
  generalize h₂ : (2^(q*c+k)).testBit l = u at hh ⊢
  cases p <;> cases u <;> first | rfl | contradiction

#print axioms labels_grid
end RectangularH3.QuotientBinary
