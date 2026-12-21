import HigherStaticOppInteger2123

namespace RectangularH3.Backwards107
open scoped Nat

def higherKLow2123 (b e u v : ℕ) : ℕ :=
  max 3 (max (b-e/2) (u ⌈/⌉ v))

def higherKHigh2123 (a b l e : ℕ) : ℕ :=
  min ((a+2)/2) (min (b/4) (min (b-(e+2)/3) ((2*l-1-e)/2)))

/-- Exact integer interval for all the k-dependent conditions except the
product budget.  All substitutions use natural subtraction. -/
theorem higher_k_interval_iff_2123 {a b l e u v k : ℕ} (hv : 0<v) :
    (higherKLow2123 b e u v ≤ k ∧ k ≤ higherKHigh2123 a b l e) ↔
    3 ≤ k ∧ 3+2*(k-3)<a ∧ k<=(b-k)/3 ∧
    2*(b-k) ≤ e ∧ e ≤ 3*(b-k) ∧ 2*k+e<2*l ∧ u≤k*v := by
  simp only [higherKLow2123, higherKHigh2123, max_le_iff, le_min_iff]
  rw [ceilDiv_le_iff_le_mul hv, Nat.mul_comm v k]
  omega

def higherKCap2123 (a b k : ℕ) : Prop :=
  (a-1)*k ≤ (a-(3+2*(k-3)))*((b-k)/3)

/-- The budget can only get more restrictive as k grows. -/
theorem higher_k_cap_lower_2123 {a b i j : ℕ} (hij : i≤j)
    (hj : higherKCap2123 a b j) : higherKCap2123 a b i := by
  unfold higherKCap2123 at *
  have h₁ : (a-1)*i ≤ (a-1)*j := Nat.mul_le_mul_left _ hij
  have h₂ : a-(3+2*(j-3)) ≤ a-(3+2*(i-3)) := by omega
  have h₃ : (b-j)/3 ≤ (b-i)/3 := by omega
  exact h₁.trans (hj.trans (Nat.mul_le_mul h₂ h₃))

def higherStaticIntegerHit2123 (a b c : ℕ) : Prop :=
  let l := L a b
  let e := deficit a b c
  let f := e-l
  let u := e*(c*l+f*(c-l))
  let v := f*l*(c-l)
  let k := higherKLow2123 b e u v
  l<e ∧ e≤2*l ∧ e<c ∧ k≤higherKHigh2123 a b l e ∧ higherKCap2123 a b k

theorem higher_static_integer_hit_iff_2123 {a b c : ℕ} (hs : Strict a b c) :
    higherStaticIntegerHit2123 a b c ↔ higherStaticBudgetHit2018 a b c := by
  let l := L a b
  let e := deficit a b c
  let f := e-l
  let u := e*(c*l+f*(c-l))
  let v := f*l*(c-l)
  let lo := higherKLow2123 b e u v
  let hi := higherKHigh2123 a b l e
  have hl : 0<l := by
    have ha := hs.first
    have hab := hs.ordered₁
    unfold l L
    omega
  have hv (he : l<e) (hc : e<c) : 0<v := by
    have hf : 0<f := by dsimp [f]; omega
    have hcl : 0<c-l := by omega
    exact Nat.mul_pos (Nat.mul_pos hf hl) hcl
  change (l<e ∧ e≤2*l ∧ e<c ∧ lo≤hi ∧ higherKCap2123 a b lo) ↔ _
  constructor
  · rintro ⟨he,he2,hc,hinterval,hcap⟩
    obtain ⟨hk,hp,hkT,hE2,hE3,hroom,hopp⟩ :=
      (higher_k_interval_iff_2123 (hv he hc)).mp
        (show higherKLow2123 b e u v ≤ lo ∧ lo≤higherKHigh2123 a b l e from
          ⟨le_rfl,hinterval⟩)
    have hb : lo≤b := by omega
    refine ⟨lo,lo-3,b-lo,by omega,by omega,hp,hkT,hcap,hE2,hE3,hroom,
      he,he2,hc, ?_⟩
    exact (higher_opposite_integer_iff_2123 hl he hc).mpr hopp
  · rintro ⟨k,n,B,hk,hb,hp,hkT,hcap,hE2,hE3,hroom,he,he2,hc,hopp⟩
    have hn : n=k-3 := by omega
    have hB : B=b-k := by omega
    have h3 : 3≤k := by omega
    subst n
    subst B
    have hopen : u≤k*v := (higher_opposite_integer_iff_2123 hl he hc).mp hopp
    obtain ⟨hlo,hhi⟩ := (higher_k_interval_iff_2123 (hv he hc)).mpr
      ⟨h3,hp,hkT,hE2,hE3,hroom,hopen⟩
    exact ⟨he,he2,hc,hlo.trans hhi,higher_k_cap_lower_2123 hlo hcap⟩

instance (a b c : ℕ) : Decidable (higherStaticIntegerHit2123 a b c) := by
  unfold higherStaticIntegerHit2123 higherKCap2123
  infer_instance

#print axioms higher_k_interval_iff_2123
#print axioms higher_k_cap_lower_2123
#print axioms higher_static_integer_hit_iff_2123
end RectangularH3.Backwards107
