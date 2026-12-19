import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-! Exact little-endian digit packing used by the G29 chunk certificates. -/
namespace RectangularH3.Packet.G29Packed

/-- The head of the list is the least significant digit. -/
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + B * pack B ds

@[simp] theorem pack_nil (B : ℕ) : pack B [] = 0 := rfl
@[simp] theorem pack_cons (B d : ℕ) (ds : List ℕ) :
    pack B (d :: ds) = d + B * pack B ds := rfl

/-- Digits < B at a fixed length can be recovered from exact packed equality.
Equal length is necessary because trailing zeroes are invisible. -/
theorem eq_of_pack_eq {B : ℕ} (hB : 0 < B) {xs ys : List ℕ}
    (hlen : xs.length = ys.length)
    (hx : ∀ d ∈ xs, d < B) (hy : ∀ d ∈ ys, d < B)
    (hpack : pack B xs = pack B ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hxb : x < B := hx x (List.mem_cons_self)
      have hyb : y < B := hy y (List.mem_cons_self)
      have hh := congrArg (· % B) hpack
      have hxy : x = y := by
        simpa only [pack_cons,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hxb,Nat.mod_eq_of_lt hyb] using hh
      subst y
      have htail : pack B xs = pack B ys := by
        apply Nat.mul_left_cancel hB
        apply Nat.add_left_cancel (n := x)
        exact hpack
      have hl : xs.length = ys.length := Nat.succ.inj hlen
      exact congrArg (List.cons x) (ih hl
        (fun d hd => hx d (List.mem_cons_of_mem _ hd))
        (fun d hd => hy d (List.mem_cons_of_mem _ hd)) htail)

theorem pack_lt_pow {B : ℕ} {xs : List ℕ}
    (hx : ∀ d ∈ xs, d < B) : pack B xs < B ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have htail : pack B xs < B ^ xs.length :=
      ih (fun d hd => hx d (List.mem_cons_of_mem _ hd))
    have hxb : x < B := hx x List.mem_cons_self
    rw [pack_cons,List.length_cons,pow_succ']
    calc
      x + B * pack B xs < B * (pack B xs + 1) := by
        rw [Nat.mul_succ]
        omega
      _ ≤ B * B ^ xs.length := Nat.mul_le_mul_left B htail

/-- Exact recovery also holds if packed data are compared modulo the
full radix range. This does not permit comparison modulo a small prime. -/
theorem eq_of_pack_modEq {B : ℕ} (hB : 0 < B) {xs ys : List ℕ}
    (hlen : xs.length = ys.length)
    (hx : ∀ d ∈ xs, d < B) (hy : ∀ d ∈ ys, d < B)
    (hpack : pack B xs ≡ pack B ys [MOD B ^ xs.length]) : xs = ys := by
  apply eq_of_pack_eq hB hlen hx hy
  have hxb := pack_lt_pow hx
  have hyb := pack_lt_pow hy
  rw [←hlen] at hyb
  change pack B xs % (B ^ xs.length) = pack B ys % (B ^ xs.length) at hpack
  simpa only [Nat.mod_eq_of_lt hxb,Nat.mod_eq_of_lt hyb] using hpack

/-- Fixed-length array version, with no explicit length transport needed. -/
theorem pack_ofFn_eq_iff {B n : ℕ} (hB : 0 < B) (x y : Fin n → ℕ)
    (hx : ∀ i, x i < B) (hy : ∀ i, y i < B) :
    pack B (List.ofFn x) = pack B (List.ofFn y) ↔ x = y := by
  constructor
  · intro h
    apply List.ofFn_injective
    apply eq_of_pack_eq hB (by simp) _ _ h
    · intro d hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      exact hx i
    · intro d hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      exact hy i
  · rintro rfl
    rfl

/-- Multiplication by one scalar distributes exactly before bounds. -/
theorem pack_map_mul (B c : ℕ) (xs : List ℕ) :
    pack B (xs.map (fun d => c*d)) = c * pack B xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,pack_cons,ih,pack_cons]
    ring

/-- Packing distributes through the exact coefficient-wise remainder/carry
expression before any coefficient is reduced modulo the prime. -/
theorem pack_zip_affine (B p : ℕ) {rs qs : List ℕ}
    (hlen : rs.length = qs.length) :
    pack B (List.zipWith (fun r q => r + p*q) rs qs) =
      pack B rs + p*pack B qs := by
  induction rs generalizing qs with
  | nil =>
    cases qs with
    | nil => simp [List.zipWith]
    | cons q qs => simp at hlen
  | cons r rs ih =>
    cases qs with
    | nil => simp at hlen
    | cons q qs =>
      rw [List.zipWith_cons_cons,pack_cons,ih (Nat.succ.inj hlen),pack_cons,pack_cons]
      ring

/-- The exact packed identity with remainders and carries gives the
coefficient-wise modular conclusion once the combined digits fit in base B. -/
theorem map_mod_of_pack_affine {B p : ℕ} (hB : 0 < B) {ds rs qs : List ℕ}
    (hlr : ds.length = rs.length) (hlq : rs.length = qs.length)
    (hd : ∀ d ∈ ds, d < B) (hr : ∀ r ∈ rs, r < p)
    (hfit : ∀ k ∈ List.zipWith (fun r q => r + p*q) rs qs, k < B)
    (hpack : pack B ds = pack B rs + p*pack B qs) :
    ds.map (· % p) = rs := by
  let cs := List.zipWith (fun r q => r + p*q) rs qs
  have hlen : ds.length = cs.length := by
    simp [cs,hlr,hlq]
  have he : ds = cs := eq_of_pack_eq hB hlen hd hfit
    (hpack.trans (pack_zip_affine B p hlq).symm)
  rw [he]
  change (List.zipWith (fun r q => r+p*q) rs qs).map (· % p) = rs
  clear he cs hlen ds hlr hd hfit hpack
  induction rs generalizing qs with
  | nil => simp [List.zipWith]
  | cons r rs ih =>
    cases qs with
    | nil => simp at hlq
    | cons q qs =>
      rw [List.zipWith_cons_cons,List.map_cons,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hr r List.mem_cons_self),
        ih (Nat.succ.inj hlq) (fun r h => hr r (List.mem_cons_of_mem _ h))]

#print axioms eq_of_pack_eq
#print axioms eq_of_pack_modEq
#print axioms map_mod_of_pack_affine
end RectangularH3.Packet.G29Packed
