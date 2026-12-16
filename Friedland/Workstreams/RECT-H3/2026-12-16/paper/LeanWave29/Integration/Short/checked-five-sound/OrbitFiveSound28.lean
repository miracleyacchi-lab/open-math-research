import OrbitFiveCore28
import OrbitAnchor28
import OrbitBinary28

/-! The small-field products checked in OrbitFiveCore28 are products of
the *literal* tangent matrix (free prototypes and fixed coordinate anchors)
with a right inverse, after restriction to one character. -/
namespace RectangularH3.OrbitFixed28.Five
open FastBinary (word)

abbrev F := ZMod 5

variable {a b c n s f r : ℕ}

def picked (w m n : ℕ) [NeZero n] (t : Fin m) : Fin n :=
  ⟨pick w n t.val, Nat.mod_lt _ (NeZero.pos n)⟩

def factor (code s a : ℕ) (t : Fin s) (i : Fin a) : F :=
  ((((code >>> (3*(t.val*a+i.val))) % 8) % 5 : ℕ) : F)

theorem coeff_cast [NeZero a] (code ax : ℕ) (t : Fin (s+f)) (i : Fin a) :
    (coeff code ax a s t i : F) =
      Anchor.fixed (picked ax f a) (factor code s a) t i := by
  obtain ⟨u,rfl⟩ := (finSumFinEquiv : Proto s f ≃ Fin (s+f)).surjective t
  unfold Anchor.fixed
  rw [Equiv.symm_apply_apply]
  cases u with
  | inl d =>
    change (coeff code ax a s d.val i.val : F) = factor code s a d i
    rw [coeff, if_pos d.isLt]
    rfl
  | inr t =>
    change (coeff code ax a s (s+t.val) i.val : F) =
      if picked ax f a t = i then (1:F) else 0
    rw [coeff, if_neg (Nat.not_lt_of_ge (Nat.le_add_right s t.val)),
      Nat.add_sub_cancel_left]
    by_cases e : picked ax f a t = i
    · have he : pick ax a t.val = i.val := congrArg Fin.val e
      rw [if_pos he, if_pos e, Nat.cast_one]
    · have he : pick ax a t.val ≠ i.val := fun h => e (Fin.ext h)
      rw [if_neg he, if_neg e, Nat.cast_zero]

theorem total_cast (l : Layout) (d : Data) (a b c s i j k r e : ℕ) :
    (components l d a b c s i j k r e : F) =
      ∑ t : Fin r, (lane l d a b c s i j k t (fun u => Lanes.digit u e) : F) := by
  unfold components
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [total, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

variable [NeZero n]
abbrev Index (l : Layout) (a b c : ℕ) (h : Fin n) :=
  Bucket (weightA a n) (picked l.B b n) (picked l.C c n) h

variable {h : Fin n} {l : Layout} {d : Data}

theorem decode_i (ha : a ≤ n) (q : Index l a b c h) :
    rowI l n h.val q.val.2.1 q.val.2.2 = q.val.1.val := by
  have hi : h - (picked l.B b n q.val.2.1 + picked l.C c n q.val.2.2) =
      weightA a n q.val.1 := by
    exact sub_eq_iff_eq_add.mpr q.property.symm
  exact (congrArg Fin.val hi).trans (Nat.mod_eq_of_lt (q.val.1.isLt.trans_le ha))

def address (q : Index l a b c h) : ℕ := q.val.2.1.val + b*q.val.2.2.val
def pos (d : Data) (q : Index l a b c h) : ℕ := read d.encoder (address q)

theorem address_inj (ha : a ≤ n) :
    Function.Injective (address (a:=a) (b:=b) (c:=c) (h:=h) (l:=l)) := by
  intro q u hu
  have hj : q.val.2.1 = u.val.2.1 := by
    apply Fin.ext
    have he := congrArg (fun v => v % b) hu
    simp only [address, Nat.add_mul_mod_self_left] at he
    simpa only [Nat.mod_eq_of_lt q.val.2.1.isLt, Nat.mod_eq_of_lt u.val.2.1.isLt] using he
  have hk : q.val.2.2 = u.val.2.2 := by
    unfold address at hu
    rw [hj] at hu
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt q.val.2.1.isLt)
      (Nat.add_left_cancel hu))
  have hi : q.val.1 = u.val.1 := by
    apply Fin.ext
    rw [← decode_i ha q, ← decode_i ha u, hj, hk]
  exact Subtype.ext (Prod.ext hi (Prod.ext hj hk))

theorem position_check (ha : a ≤ n) (hr : s+f ≤ 12)
    (hc : accepted l d a b c s f n h.val = true) (q : Index l a b c h) :
    pos d q < d.cols ∧ read d.decoder (pos d q) = address q ∧
    ∀ e, e < d.cols →
      components l d a b c s q.val.1 q.val.2.1 q.val.2.2 (s+f) e % 5 =
        if pos d q = e then 1 else 0 :=
  at_row hc hr q.val.1.isLt q.val.2.1.isLt q.val.2.2.isLt (decode_i ha q)

theorem position_inj (ha : a ≤ n) (hr : s+f ≤ 12)
    (hc : accepted l d a b c s f n h.val = true) :
    Function.Injective (pos (a:=a) (b:=b) (c:=c) (h:=h) (l:=l) d) := by
  intro q u hu
  apply address_inj ha
  rw [← (position_check ha hr hc q).2.1, ← (position_check ha hr hc u).2.1, hu]

def inverse (l : Layout) (d : Data) (a b c r : ℕ) (h : Fin n) :
    Matrix (ArmIndex a b c r) (Index l a b c h) F :=
  fun (t,o) q => match o with
  | .inl i => (Lanes.digit (word d.u a t i) (pos d q) : F)
  | .inr (.inl j) => (Lanes.digit (word d.v b t j) (pos d q) : F)
  | .inr (.inr k) => (Lanes.digit (word d.w c t k) (pos d q) : F)

variable [NeZero a] [NeZero b] [NeZero c]
theorem identity (ha : a ≤ n) (hr : s+f ≤ 12)
    (hc : accepted l d a b c s f n h.val = true) :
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
    _ = (components l d a b c s q.val.1 q.val.2.1 q.val.2.2 (s+f) (pos d u) : F) := by
      rw [total_cast]
      apply Finset.sum_congr rfl
      intro t _
      simp only [lane, Nat.cast_add, Nat.cast_mul, P, inverse, ← coeff_cast]
      ring
    _ = _ := by
      rw [← ZMod.natCast_mod _ 5, (position_check ha hr hc q).2.2 (pos d u)
        (position_check ha hr hc u).1]
      simp [(position_inj (h:=h) ha hr hc).eq_iff]

theorem good (ha : a ≤ n) (hr : s+f ≤ 12)
    (hc : accepted l d a b c s f n h.val = true) :
    Anchor.Good (weightA a n) (picked l.B b n) (picked l.C c n)
      (picked l.ax f a) (picked l.ay f b) (picked l.az f c) s h F :=
  ⟨_,_,_,Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_,identity (h:=h) ha hr hc⟩⟩

#print axioms coeff_cast
#print axioms identity
#print axioms good
end RectangularH3.OrbitFixed28.Five
