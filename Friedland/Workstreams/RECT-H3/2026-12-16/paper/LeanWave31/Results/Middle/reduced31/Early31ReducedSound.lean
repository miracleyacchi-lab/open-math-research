import Early31Reduced
import OrbitFiveSound28

/-! Reduced coefficients have the same image in ZMod 5. Reuse the original
layout, factors and matrix inverse; only the packed arithmetic changes. -/
namespace RectangularH3.OrbitFixed28.Five
open FastBinary (word)

variable {a b c n s f r : ℕ}

theorem redTotal_cast (l : Layout) (d : Data) (a b c s i j k r e : ℕ) :
    (redComponents l d a b c s i j k r e : F) =
      ∑ t : Fin r, (redLane l d a b c s i j k t (fun u => Lanes.digit u e) : F) := by
  unfold redComponents
  induction r with
  | zero => simp [redTotal]
  | succ r ih =>
    rw [redTotal, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

variable [NeZero n]
variable {h : Fin n} {l : Layout} {d : Data}

theorem redPosition_check (ha : a ≤ n) (hr : s+f ≤ 48)
    (hc : redAccepted l d a b c s f n h.val = true) (q : Index l a b c h) :
    pos d q < d.cols ∧ read d.decoder (pos d q) = address q ∧
    ∀ e, e < d.cols →
      redComponents l d a b c s q.val.1 q.val.2.1 q.val.2.2 (s+f) e % 5 =
        if pos d q = e then 1 else 0 :=
  redAt_row hc hr q.val.1.isLt q.val.2.1.isLt q.val.2.2.isLt (decode_i ha q)

theorem redPosition_inj (ha : a ≤ n) (hr : s+f ≤ 48)
    (hc : redAccepted l d a b c s f n h.val = true) :
    Function.Injective (pos (a:=a) (b:=b) (c:=c) (h:=h) (l:=l) d) := by
  intro q u hu
  apply address_inj ha
  rw [← (redPosition_check ha hr hc q).2.1, ← (redPosition_check ha hr hc u).2.1, hu]

variable [NeZero a] [NeZero b] [NeZero c]
theorem redIdentity (ha : a ≤ n) (hr : s+f ≤ 48)
    (hc : redAccepted l d a b c s f n h.val = true) :
    Anchor.matrix (weightA a n) (picked l.B b n) (picked l.C c n)
      (picked l.ax f a) (picked l.ay f b) (picked l.az f c) h
      (factor d.x s a) (factor d.y s b) (factor d.z s c) *
      inverse l d a b c (s+f) h = 1 := by
  ext q u
  let P := fun v : ArmIndex a b c (s+f) => inverse l d a b c (s+f) h v u
  change (tangentMatrix
      (Anchor.fixed (picked l.ax f a) (factor d.x s a))
      (Anchor.fixed (picked l.ay f b) (factor d.y s b))
      (Anchor.fixed (picked l.az f c) (factor d.z s c))).mulVec P
    (q.val.1,q.val.2.1,q.val.2.2) = _
  rw [tangentMatrix_action, Matrix.one_apply]
  calc
    _ = (redComponents l d a b c s q.val.1 q.val.2.1 q.val.2.2 (s+f) (pos d u) : F) := by
      rw [redTotal_cast]
      apply Finset.sum_congr rfl
      intro t _
      simp only [redLane, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, P, inverse, ← coeff_cast]
      ring
    _ = _ := by
      rw [← ZMod.natCast_mod _ 5, (redPosition_check ha hr hc q).2.2 (pos d u)
        (redPosition_check ha hr hc u).1]
      simp [(redPosition_inj (h:=h) ha hr hc).eq_iff]

theorem redGood (ha : a ≤ n) (hr : s+f ≤ 48)
    (hc : redAccepted l d a b c s f n h.val = true) :
    Anchor.Good (weightA a n) (picked l.B b n) (picked l.C c n)
      (picked l.ax f a) (picked l.ay f b) (picked l.az f c) s h F :=
  ⟨_,_,_,Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_,redIdentity (h:=h) ha hr hc⟩⟩

#print axioms redIdentity
#print axioms redGood
end RectangularH3.OrbitFixed28.Five
