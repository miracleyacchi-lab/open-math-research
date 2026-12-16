import PacketCanonical
import Mathlib.Tactic.Linarith

/-!
# Eliminating the arithmetic gate throughout a divisible band

A single equal-count packet per donor covers an entire region of true
critical ranks. No checking of individual labels or receiver cuts occurs
in this theorem. Natural subtraction is never used as signed subtraction.
-/
namespace RectangularH3.Packet

open scoped Nat

variable {a b c m z : ℕ}

/-- Both endpoints of the true ceiling interval, including the strict one. -/
theorem ceiling_bounds (hz : z = a+b+c-2) (hp : 0 < z) :
    a*b*c ≤ expected a b c * z ∧ expected a b c * z < a*b*c + z := by
  rw [expected,← hz]
  constructor
  · rw [Nat.mul_comm _ z]
    exact (ceilDiv_le_iff_le_mul hp).mp le_rfl
  · rw [Nat.ceilDiv_eq_add_pred_div]
    have hh := Nat.div_mul_le_self (a*b*c+z-1) z
    omega

/-- Relate the affine dimension budget directly to the slot count. -/
theorem uniform_room (hm : m ≤ b) (hd : b ≤ m+m) (hc : m+m ≤ c)
    (hz : z+2 = a+b+c) (hb : b*c ≤ m*z) :
    (b-m)*(c-m-m) ≤ a*m-m-m + m*(m+m-b) := by
  have hk : b-m+m=b := by omega
  have ht : c-m-m+m+m=c := by omega
  have hv : m+m-b+b=m+m := by omega
  have hh : (b-m)*(c-m-m)+m+m ≤ a*m+m*(m+m-b) := by
    linarith only [hb,congrArg (fun x => x*(c-m-m)) hk,congrArg (fun x => b*x) ht,
      congrArg (fun x => m*x) ht,congrArg (fun x => m*x) hv,congrArg (fun x => m*x) hz]
  omega

theorem divisible_geometric (ha : 4 ≤ a) (hb : 4 ≤ b) (hcpos : 0 < c) (hr : expected a b c = a*m)
    (hm : b ≤ 2*m) (hc : 3*m ≤ c) (hw : 3*m < 2*b) :
    GridSpan a b c (expected a b c) := by
  let z := a+b+c-2
  have hz : z+2 = a+b+c := by unfold z; omega
  have hp : 0 < z := by omega
  have hce := (ceiling_bounds (a:=a) (b:=b) (c:=c) rfl hp).1
  rw [hr,mul_assoc a b c,mul_assoc a m z] at hce
  have hbudget : b*c ≤ m*z := Nat.le_of_mul_le_mul_left hce (by omega)
  have hcount := Nat.mul_le_mul_right m (show 3 ≤ a by omega)
  have hroom := uniform_room (m:=m) (by omega : m ≤ b) (by omega) (by omega) hz hbudget
  rw [hr]
  apply cyclic_primary (fun _ : Fin a => m) (by omega) (by simp) (by omega)
  intro i
  exact ⟨by omega,by omega,by omega,by omega,by omega,hroom,by omega⟩

/-- The two upper guards are just arithmetic on the ceiling slack. -/
theorem divisible_band (ha : 4 ≤ a) (hb : 4 ≤ b) (hcpos : 0 < c) (hd : a ∣ expected a b c)
    (hl : L a b ≤ c) (ht : 2*b+2 ≤ a+c)
    (hw : 3*(L a b+c) ≤ a*b*(2*L a b-c)) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨m,hr⟩ := hd
  let z := L a b + c
  have hz : z = a+b+c-2 := by unfold z L; omega
  have hp : 0 < z := by omega
  obtain ⟨h₀,h₁⟩ := ceiling_bounds hz hp
  rw [hr] at h₀ h₁
  apply divisible_geometric ha hb hcpos hr
  · have hh : b*c ≤ m*z := by
      rw [mul_assoc a b c,mul_assoc a m z] at h₀
      exact Nat.le_of_mul_le_mul_left h₀ (by omega)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < c by omega)
    have hk : z ≤ 2*c := by unfold z; omega
    linarith only [hh,Nat.mul_le_mul_left m hk]
  · have hz3 : 3*b ≤ z := by omega
    have hx : 3*m*(a*z) < (c+1)*(a*z) := by
      linarith only [h₁,Nat.mul_le_mul_right (a*c) hz3,
        Nat.mul_le_mul_right z (show 3 ≤ a by omega)]
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hx)
  · have hl' : c ≤ 2*L a b := by
      by_contra! he
      rw [Nat.sub_eq_zero_of_le he.le,mul_zero] at hw
      unfold z at hp
      omega
    have he : 2*L a b-c+c=2*L a b := Nat.sub_add_cancel hl'
    have hx : 3*m*(a*z) < 2*b*(a*z) := by
      change 3*z ≤ _ at hw
      have he' : 2*L a b-c+c+c+c=2*z := by unfold z; omega
      linarith only [h₁,hw,congrArg (fun t => (a*b)*t) he']
    exact Nat.lt_of_mul_lt_mul_right hx

theorem divisible_free (ha : 4 ≤ a) (hb : 4 ≤ b) (hd : a ∣ expected a b c)
    (hl : L a b ≤ c) (ht : 2*b+2 ≤ a+c) (hu : c+6 ≤ 2*L a b) :
    GridSpan a b c (expected a b c) := by
  have he : 6 ≤ 2*L a b - c := by omega
  have hL : L a b = a+b-2 := rfl
  apply divisible_band ha hb (by omega) hd hl ht
  have h₁ := Nat.mul_le_mul_right b ha
  have h₂ := Nat.mul_le_mul_left a hb
  have hc := Nat.mul_le_mul_left (a*b) he
  omega

/-- In particular, for every permitted first dimension, the entire band
between the longer of L and 2b+2−a and the lower seam's upper endpoint. -/
theorem divisible_lower (hs : Strict a b c) (hd : a ∣ expected a b c)
    (hl : L a b ≤ c) (ht : 2*b+2 ≤ a+c) (hu : c+6 ≤ 2*L a b) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  exact divisible_free ha (by omega) hd hl ht hu

/-- A genuine bounded-grid witness remains so after transposing the first
two factors. The three velocity terms are reordered, not tested anew. -/
theorem swap_grid {r : ℕ} (h : GridSpan b a c r) : GridSpan a b c r := by
  unfold GridSpan at h ⊢
  rw [Nat.mul_comm b a] at h
  obtain ⟨y,x,z,hxyz⟩ := h
  refine ⟨x,y,z,fun T => ?_⟩
  obtain ⟨v,u,w,he⟩ := hxyz (fun j i k => T i j k)
  refine ⟨u,v,w,fun i j k => ?_⟩
  exact (he j i k).trans (Finset.sum_congr rfl (fun _ _ => by ring))

theorem transposed_lower (hs : Strict a b c) (hd : b ∣ expected a b c)
    (hl : L a b ≤ c) (hu : c+6 ≤ 2*L a b) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have he : expected b a c = expected a b c := by
    unfold expected
    rw [Nat.mul_comm b a,Nat.add_comm b a]
  have hL : L b a = L a b := by unfold L; rw [Nat.add_comm b a]
  apply swap_grid
  rw [← he]
  exact divisible_free (by omega) ha (he.symm ▸ hd) (by rwa [hL])
    (by unfold L at hl; omega) (by rwa [hL])

#print axioms transposed_lower
#print axioms divisible_geometric
#print axioms divisible_band
#print axioms divisible_lower

end RectangularH3.Packet
