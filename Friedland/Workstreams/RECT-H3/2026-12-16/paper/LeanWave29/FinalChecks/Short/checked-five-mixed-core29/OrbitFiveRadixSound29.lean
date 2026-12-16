import OrbitFiveRadix29
import OrbitFiveSound28

/-! A single verified character certificate can also prove its reflected
character: reflect every factor coordinate, and index the columns of the
right inverse by the corresponding reflected mixed-radix address. -/
namespace RectangularH3.OrbitFixed28.Five.Radix29

variable {a b c s n : ℕ} [NeZero n] {h : Fin n} {d : Data}

def flip (e : Bool) {m : ℕ} (i : Fin m) : Fin m := if e then i.rev else i

def reflect (e : Bool) (q : TensorIndex a b c) : TensorIndex a b c :=
  (flip e q.1, flip e q.2.1, flip e q.2.2)

theorem reflect_inj (e : Bool) :
    Function.Injective (reflect (a:=a) (b:=b) (c:=c) e) := by
  have h (q : TensorIndex a b c) : reflect e (reflect e q) = q := by
    cases e <;> simp [reflect,flip]
  intro q r hr
  rw [← h q, hr, h]

theorem reflected_sum (q : TensorIndex a b c) :
    mixed (reflect true q) + mixed q + 1 = a*b*c := by
  have hi : (flip true q.1).val + q.1.val + 1 = a := by
    simp only [flip, if_true, Fin.val_rev]; omega
  have hj : (flip true q.2.1).val + q.2.1.val + 1 = b := by
    simp only [flip, if_true, Fin.val_rev]; omega
  have hk : (flip true q.2.2).val + q.2.2.val + 1 = c := by
    simp only [flip, if_true, Fin.val_rev]; omega
  unfold reflect mixed
  dsimp only
  calc
    _ = ((flip true q.1).val + q.1.val + 1) +
        a*((flip true q.2.1).val + q.2.1.val + 1) +
        a*b*((flip true q.2.2).val + q.2.2.val + 1) - (a+a*b) := by
          rw [← Nat.add_sub_cancel (flip true q.1).val 0]
          simp only [Nat.add_zero,Nat.sub_zero]
          symm
          exact Nat.sub_eq_of_eq_add (by ring)
    _ = _ := by rw [hi,hj,hk]; omega

def code (a b c n h : ℕ) (e : Bool) : ℕ :=
  if e then (a*b*c-1-h)%n else h

def addr (e : Bool) (q : Radix a b c h) : ℕ :=
  mixed (reflect e q.val) / n

theorem decode (e : Bool) (q : Radix a b c h) :
    code a b c n h.val e + n * addr e q = mixed (reflect e q.val) := by
  cases e with
  | false => exact reassemble q
  | true =>
    have he : a*b*c-1-h.val = mixed (reflect true q.val) + n*position q := by
      have hx := reflected_sum q.val
      rw [← reassemble q] at hx
      omega
    simp only [code, if_true, he, Nat.add_mul_mod_self_left, addr]
    exact Nat.mod_add_div _ _

theorem addr_inj (e : Bool) :
    Function.Injective (addr (h:=h) (a:=a) (b:=b) (c:=c) e) := by
  intro q r eq
  apply Subtype.ext
  apply reflect_inj e
  apply mixed_inj
  rw [← decode e q, ← decode e r, eq]

theorem apply_test {e : Bool} (hr : s ≤ 12)
    (hp : test d a b c s n (code a b c n h.val e) = true) (q : Radix a b c h) :
    addr e q < d.cols ∧
    ∀ j, j < d.cols →
      components flat d a b c s (flip e q.val.1) (flip e q.val.2.1)
        (flip e q.val.2.2) s j % 5 = if addr e q = j then 1 else 0 := by
  rw [test, Bool.and_eq_true] at hp
  have hq := mixed_lt (reflect e q.val)
  have ht : addr e q < a*b*c/n+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hq.le)
  have hv := Binary.checked hp.2 (addr e q) ht
  obtain ⟨hi,hj,hk⟩ := decode_mixed (reflect e q.val)
  simp only [checkRow, decode e q, if_pos hq, hi,hj,hk, Bool.and_eq_true,decide_eq_true_eq] at hv
  have hmask := hp.1
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hmask
  rw [hmask.1.1.2] at hv
  obtain ⟨h1,h2⟩ := totals (l:=flat) (s:=s) hp.1 (flip e q.val.1).isLt
    (flip e q.val.2.1).isLt (flip e q.val.2.2).isLt (Nat.le_refl _)
  exact ⟨hv.1,Lanes.checked hv.1 h1 (fun i hi => by have := h2 i hi; omega) hv.2⟩

def right (d : Data) (a b c s : ℕ) (h : Fin n) (e : Bool) :
    Matrix (ArmIndex a b c s) (Radix a b c h) F :=
  fun (t,arm) q => match arm with
  | .inl i => (Lanes.digit (FastBinary.word d.u a t (flip e i)) (addr e q) : F)
  | .inr (.inl j) => (Lanes.digit (FastBinary.word d.v b t (flip e j)) (addr e q) : F)
  | .inr (.inr k) => (Lanes.digit (FastBinary.word d.w c t (flip e k)) (addr e q) : F)

theorem free_coeff {m : ℕ} (D a₀ : ℕ) (t : Fin s) (i : Fin m) :
    (coeff D a₀ m s t i : F) = factor D s m t i := by
  rw [coeff, if_pos t.isLt]
  rfl

theorem checked_identity {e : Bool} (hr : s ≤ 12)
    (hp : test d a b c s n (code a b c n h.val e) = true) :
    block (weightA a n) (weightB a b n) (weightC a b c n) h
      (fun t i => factor d.x s a t (flip e i))
      (fun t j => factor d.y s b t (flip e j))
      (fun t k => factor d.z s c t (flip e k)) *
      right d a b c s h e = 1 := by
  ext q u
  let P := fun v : ArmIndex a b c s => right d a b c s h e v u
  change (tangentMatrix
      (fun t i => factor d.x s a t (flip e i))
      (fun t j => factor d.y s b t (flip e j))
      (fun t k => factor d.z s c t (flip e k))).mulVec P
    (q.val.1,q.val.2.1,q.val.2.2) = _
  rw [tangentMatrix_action, Matrix.one_apply]
  calc
    _ = (components flat d a b c s (flip e q.val.1) (flip e q.val.2.1)
        (flip e q.val.2.2) s (addr e u) : F) := by
      rw [total_cast]
      apply Finset.sum_congr rfl
      intro t _
      simp only [lane, Nat.cast_add, Nat.cast_mul, P, right, free_coeff]
      ring
    _ = _ := by
      rw [← ZMod.natCast_mod _ 5, (apply_test hr hp q).2 (addr e u) (apply_test hr hp u).1]
      simp [(addr_inj (h:=h) e).eq_iff]

theorem has_block {e : Bool} (hr : s ≤ 12)
    (hp : test d a b c s n (code a b c n h.val e) = true) :
    HasBlock (weightA a n) (weightB a b n) (weightC a b c n) s h (ZMod 5) :=
  ⟨_,_,_,Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_,checked_identity (h:=h) (e:=e) hr hp⟩⟩

#print axioms reflected_sum
#print axioms checked_identity
#print axioms has_block
end RectangularH3.OrbitFixed28.Five.Radix29
