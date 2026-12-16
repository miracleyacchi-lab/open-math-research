import OrbitZipCenter29
import OrbitZipDual29
import OrbitZipLookup29
import OrbitFiveSound28

/-! The exact convolution and the short row lookup are used only to
prove a right inverse for the original, uncompressed tangent matrix.
All factors, including the common coordinate anchors, are explicit. -/
namespace RectangularH3.OrbitFixed28.Five.Packed
open Lanes (digit)
variable {a b c n s f rev : ℕ} [NeZero n]
variable {h : Fin n} {l : Layout} {d : Data}

theorem lookup_key (q : Index l a b c h) :
    key l n h.val q.val.1 q.val.2.2 = pick l.B n q.val.2.1 := by
  have hj : h - (weightA a n q.val.1 + picked l.C c n q.val.2.2) =
      picked l.B b n q.val.2.1 := by
    apply sub_eq_iff_eq_add.mpr
    exact q.property.symm.trans (add_left_comm _ _ _)
  exact congrArg Fin.val hj

theorem checked_position
    (hc : sparse rev l d a b c s f n h.val = true) (q : Index l a b c h) :
    pos d q < d.cols ∧ read d.decoder (pos d q) = address q ∧
    Lanes.ok (full l d a b c s q.val.1 q.val.2.1 q.val.2.2 (s+f) &&&
      centers (s+f) d.cols) ((s+f)*pos d q+(s+f-1)) d.longMask = true := by
  have ht := visited hc q.val.1.isLt q.val.2.1.isLt q.val.2.2.isLt (lookup_key q)
  simp only [visit, if_pos q.val.2.1.isLt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  exact ⟨ht.1.1,ht.1.2,ht.2⟩

theorem position_unique (ha : a ≤ n)
    (hc : sparse rev l d a b c s f n h.val = true) :
    Function.Injective (pos (a:=a) (b:=b) (c:=c) (h:=h) (l:=l) d) := by
  intro q u hu
  apply address_inj ha
  rw [← (checked_position hc q).2.1, ← (checked_position hc u).2.1,hu]

theorem dot_cast (w : ℕ) (u v : ℕ → ℕ) (j r : ℕ) :
    (dot w u v j r : F) =
      ∑ t : Fin r, ((u t * v t * digit w (j+t) : ℕ) : F) := by
  induction r with
  | zero => simp [dot]
  | succ r ih =>
    rw [dot,Nat.cast_add,ih,Fin.sum_univ_castSucc]
    rfl

def right (l : Layout) (d : Data) (a b c r : ℕ) (h : Fin n) :
    Matrix (ArmIndex a b c r) (Index l a b c h) F :=
  fun (t,o) q => match o with
  | .inl i => (digit (d.u.at i) (r*pos d q+t) : F)
  | .inr (.inl j) => (digit (d.v.at j) (r*pos d q+t) : F)
  | .inr (.inr k) => (digit (d.w.at k) (r*pos d q+t) : F)

variable [NeZero a] [NeZero b] [NeZero c]

theorem right_identity (ha : a ≤ n) (hp : 0<s+f) (hr : s+f ≤ 12)
    (hc : sparse rev l d a b c s f n h.val = true) :
    Anchor.matrix (weightA a n) (picked l.B b n) (picked l.C c n)
      (picked l.ax f a) (picked l.ay f b) (picked l.az f c) h
      (factor d.x s a) (factor d.y s b) (factor d.z s c) *
      right l d a b c (s+f) h = 1 := by
  have hv := hc
  rw [sparse,Bool.and_eq_true,Bool.and_eq_true] at hv
  have hvalid := hv.1.2
  simp only [validZip,Bool.and_eq_true,beq_iff_eq] at hvalid
  ext q u
  let P := fun v : ArmIndex a b c (s+f) => right l d a b c (s+f) h v u
  change (tangentMatrix
      (Anchor.fixed (picked l.ax f a) (factor d.x s a))
      (Anchor.fixed (picked l.ay f b) (factor d.y s b))
      (Anchor.fixed (picked l.az f c) (factor d.z s c))).mulVec P
    (q.val.1,q.val.2.1,q.val.2.2) = _
  rw [tangentMatrix_action, Matrix.one_apply]
  calc
    _ = (digit (full l d a b c s q.val.1 q.val.2.1 q.val.2.2 (s+f))
        ((s+f)*pos d u+(s+f-1)) : F) := by
      rw [full_digit hv.1.2 q.val.1.isLt q.val.2.1.isLt q.val.2.2.isLt hr]
      simp only [Nat.cast_add, dot_cast, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Nat.cast_mul,P,right,← coeff_cast]
      ring
    _ = _ := by
      have hz := (checked_position hc q).2.2
      rw [hvalid.1.1.2] at hz
      rw [← ZMod.natCast_mod _ 5, center_ok hp hz (pos d u) (checked_position hc u).1]
      simp [(position_unique (h:=h) ha hc).eq_iff]

theorem good_zip (ha : a ≤ n) (hp : 0<s+f) (hr : s+f ≤ 12)
    (hc : sparse rev l d a b c s f n h.val = true) :
    Anchor.Good (weightA a n) (picked l.B b n) (picked l.C c n)
      (picked l.ax f a) (picked l.ay f b) (picked l.az f c) s h F :=
  ⟨_,_,_,Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_,right_identity (h:=h) ha hp hr hc⟩⟩

#print axioms lookup_key
#print axioms right_identity
#print axioms good_zip
end RectangularH3.OrbitFixed28.Five.Packed
