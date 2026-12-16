import OrbitCheck28
import OrbitBucket28
import FastBinaryTangent

/-! Weight h consists exactly of integers h+n*t in a mixed-radix
enumeration.  A right inverse for the tangent matrix compressed to this
weight is rechecked directly, bit-parallel over F₂. -/
namespace RectangularH3.OrbitFixed28
variable {a b c n s : ℕ}

def mixed (q : TensorIndex a b c) : ℕ :=
  q.1.val + a * (q.2.1.val + b * q.2.2.val)

private theorem pair_lt {a b : ℕ} (i : Fin a) {j : ℕ} (hj : j < b) :
    i.val + a*j < a*b := by
  calc
    _ < a + a*j := Nat.add_lt_add_right i.isLt _
    _ = a*(j+1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left a hj

theorem mixed_lt (q : TensorIndex a b c) : mixed q < a*b*c := by
  rw [Nat.mul_assoc]
  exact pair_lt q.1 (pair_lt q.2.1 q.2.2.isLt)

private theorem unpair {a : ℕ} (i : Fin a) (u : ℕ) :
    (i.val + a*u) % a = i.val ∧ (i.val + a*u)/a = u := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),
    Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem decode_mixed (q : TensorIndex a b c) :
    mixed q % a = q.1.val ∧ (mixed q/a)%b = q.2.1.val ∧ mixed q/a/b = q.2.2.val := by
  obtain ⟨hi,hd⟩ := unpair q.1 (q.2.1.val+b*q.2.2.val)
  exact ⟨hi, by unfold mixed; rw [hd]; exact unpair q.2.1 q.2.2.val⟩

theorem mixed_inj : Function.Injective (mixed (a:=a) (b:=b) (c:=c)) := by
  intro q r e
  obtain ⟨hi,hj,hk⟩ := decode_mixed q
  rw [e] at hi hj hk
  obtain ⟨ri,rj,rk⟩ := decode_mixed r
  exact Prod.ext (Fin.ext (hi.symm.trans ri))
    (Prod.ext (Fin.ext (hj.symm.trans rj)) (Fin.ext (hk.symm.trans rk)))

def weightA (a n : ℕ) [NeZero n] (i : Fin a) : Fin n :=
  ⟨i.val%n, Nat.mod_lt _ (NeZero.pos n)⟩
def weightB (a b n : ℕ) [NeZero n] (j : Fin b) : Fin n :=
  ⟨(a*j.val)%n, Nat.mod_lt _ (NeZero.pos n)⟩
def weightC (a b c n : ℕ) [NeZero n] (k : Fin c) : Fin n :=
  ⟨(a*b*k.val)%n, Nat.mod_lt _ (NeZero.pos n)⟩

variable [NeZero n]

abbrev Radix (a b c : ℕ) (h : Fin n) :=
  Bucket (weightA a n) (weightB a b n) (weightC a b c n) h

variable {h : Fin n}
def position (q : Radix a b c h) : ℕ := mixed q.val / n

theorem reassemble (q : Radix a b c h) : h.val+n*position q = mixed q.val := by
  have eq : mixed q.val % n = h.val := by
    refine Eq.trans ?_ (congrArg Fin.val q.property)
    rw [Fin.val_add, Fin.val_add]
    change _ = (q.val.1.val%n + (((a*q.val.2.1.val)%n + (a*b*q.val.2.2.val)%n)%n))%n
    rw [← Nat.add_mod (a*q.val.2.1.val) (a*b*q.val.2.2.val) n, ← Nat.add_mod]
    unfold mixed
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [← eq]
  exact Nat.mod_add_div _ _

theorem position_injective :
    Function.Injective (position (a:=a) (b:=b) (c:=c) (h:=h)) := by
  intro i j e
  apply Subtype.ext
  apply mixed_inj
  rw [← reassemble i, ← reassemble j, e]

theorem row_checked {d : FastBinary.Data}
    (hp : binaryBucket d a b c s n h.val = true) (q : Radix a b c h) :
    Binary.accum (FastBinary.block d a b c q.val.1 q.val.2.1 q.val.2.2) s = 2^(position q) := by
  have hq : position q < a*b*c/n+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (mixed_lt q.val).le)
  have hv := Binary.checked (p:=binaryRow d a b c s n h.val) hp (position q) hq
  obtain ⟨hi,hj,hk⟩ := decode_mixed q.val
  unfold binaryRow at hv
  simp only [reassemble q, if_pos (mixed_lt q.val), hi,hj,hk] at hv
  exact eq_of_beq hv

open Binary (F bit bit_accum val factor accum)
open FastBinary (word bit_block)

def inverse (d : FastBinary.Data) (a b c s : ℕ) (h : Fin n) :
    Matrix (ArmIndex a b c s) (Radix a b c h) F :=
  fun (t,arm) q => match arm with
  | .inl i => bit (word d.u a t i) (position q)
  | .inr (.inl j) => bit (word d.v b t j) (position q)
  | .inr (.inr k) => bit (word d.w c t k) (position q)

theorem bucket_identity {d : FastBinary.Data}
    (hp : binaryBucket d a b c s n h.val = true) :
    block (weightA a n) (weightB a b n) (weightC a b c n) h
        (factor d.x s a) (factor d.y s b) (factor d.z s c) *
      inverse d a b c s h = 1 := by
  ext r l
  let q := fun v : ArmIndex a b c s => inverse d a b c s h v l
  change (tangentMatrix (factor d.x s a) (factor d.y s b) (factor d.z s c)).mulVec q
    (r.val.1,r.val.2.1,r.val.2.2) = _
  rw [tangentMatrix_action, Matrix.one_apply]
  calc
    _ = bit (accum (FastBinary.block d a b c r.val.1 r.val.2.1 r.val.2.2) s) (position l) := by
      rw [bit_accum]
      apply Finset.sum_congr rfl
      intro t _
      exact (bit_block d a b c r.val.1 r.val.2.1 r.val.2.2 t (position l)).symm
    _ = _ := by
      rw [row_checked hp r, bit, Nat.testBit_two_pow]
      simp [val, position_injective.eq_iff]

theorem hasBlock_of_binary {d : FastBinary.Data}
    (hp : binaryBucket d a b c s n h.val = true) :
    HasBlock (weightA a n) (weightB a b n) (weightC a b c n) s h (ZMod 2) :=
  ⟨_,_,_,Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,bucket_identity (h:=h) hp⟩⟩

#print axioms reassemble
#print axioms bucket_identity
#print axioms hasBlock_of_binary
end RectangularH3.OrbitFixed28
