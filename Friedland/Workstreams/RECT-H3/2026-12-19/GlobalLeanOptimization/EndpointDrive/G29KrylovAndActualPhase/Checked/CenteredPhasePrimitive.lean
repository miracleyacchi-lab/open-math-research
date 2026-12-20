import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace RectangularH3.Centered.PhasePrimitive

def floorStep (a x i : ℕ) : ℕ :=
  (i+1)*x/a-i*x/a

theorem floorStep_period {a x p q : ℕ} (ha : 0<a) (hp : p*x=a*q)
    (i : ℕ) : floorStep a x (i+p) = floorStep a x i := by
  unfold floorStep
  have h₁ : (i+p+1)*x = (i+1)*x+a*q := by rw [← hp]; ring
  have h₂ : (i+p)*x = i*x+a*q := by rw [← hp]; ring
  rw [h₁,h₂,Nat.add_mul_div_left _ _ ha,Nat.add_mul_div_left _ _ ha]
  omega

/-- Both the roster increment (x=R) and distributed slack increment (x=σ)
can use the same period a/g whenever g divides a and x. -/
theorem floorStep_period_of_common_divisor {a x g : ℕ} (ha : 0<a) (hg : 0<g)
    (hga : g ∣ a) (hgx : g ∣ x) (i : ℕ) :
    floorStep a x (i+a/g) = floorStep a x i := by
  obtain ⟨p,rfl⟩ := hga
  obtain ⟨q,rfl⟩ := hgx
  rw [Nat.mul_div_cancel_left _ hg]
  apply floorStep_period ha (q:=q)
  ring

theorem roster_slack_shared_period {a r s : ℕ} (ha : 0<a)
    (hs : Nat.gcd a r ∣ s) (i : ℕ) :
    floorStep a r (i+a/(Nat.gcd a r)) = floorStep a r i ∧
      floorStep a s (i+a/(Nat.gcd a r)) = floorStep a s i := by
  have hg : 0 < Nat.gcd a r := Nat.gcd_pos_of_pos_left _ ha
  exact ⟨floorStep_period_of_common_divisor ha hg (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _) i,
    floorStep_period_of_common_divisor ha hg (Nat.gcd_dvd_left _ _) hs i⟩

def signedPrefix (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => signedPrefix f n + f n

theorem prefix_add_period {f : ℕ → ℤ} {p : ℕ}
    (hf : ∀ i, f (i+p) = f i) (n : ℕ) :
    signedPrefix f (n+p) = signedPrefix f n + signedPrefix f p := by
  induction n with
  | zero => simp [signedPrefix]
  | succ n ih =>
    have h : n+1+p = (n+p)+1 := by omega
    rw [h,signedPrefix,ih,hf,signedPrefix]
    ring

theorem prefix_mul_period {f : ℕ → ℤ} {p : ℕ}
    (hf : ∀ i, f (i+p) = f i) (g : ℕ) :
    signedPrefix f (g*p) = (g : ℤ) * signedPrefix f p := by
  induction g with
  | zero => simp [signedPrefix]
  | succ g ih =>
    rw [Nat.succ_mul,prefix_add_period hf,ih]
    push_cast
    ring

/-- Zero balance around the entire roster implies zero balance on one
period, hence its signed running totals and centered selections repeat. -/
theorem balanced_prefix_period {f : ℕ → ℤ} {p g : ℕ}
    (hg : 0<g) (hf : ∀ i, f (i+p) = f i) (hz : signedPrefix f (g*p)=0) (n : ℕ) :
    signedPrefix f (n+p) = signedPrefix f n := by
  rw [prefix_mul_period hf] at hz
  have hg' : (g : ℤ) ≠ 0 := by omega
  have hp := (mul_eq_zero.mp hz).resolve_left hg'
  rw [prefix_add_period hf,hp,add_zero]

theorem balanced_shifted_primitive_period {f : ℕ → ℤ} {p g : ℕ}
    (hg : 0<g) (hf : ∀ i, f (i+p) = f i) (hz : signedPrefix f (g*p)=0)
    (shift : ℤ) (i : ℕ) :
    signedPrefix f (i+p+1)+shift = signedPrefix f (i+1)+shift := by
  rw [show i+p+1 = (i+1)+p by omega, balanced_prefix_period hg hf hz]

#print axioms roster_slack_shared_period
#print axioms balanced_shifted_primitive_period
end RectangularH3.Centered.PhasePrimitive
