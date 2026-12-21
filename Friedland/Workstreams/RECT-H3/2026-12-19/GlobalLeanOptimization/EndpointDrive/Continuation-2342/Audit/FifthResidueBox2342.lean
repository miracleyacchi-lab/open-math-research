import V21ThreePeaks2320
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

namespace RectangularH3.V21Windows

def prodUpper (k lo hi : ℤ) := max (k*lo) (k*hi)

theorem prod_le_upper2342 {k lo x hi : ℤ} (hl : lo≤x) (hh : x≤hi) :
    k*x ≤ prodUpper k lo hi := by
  by_cases hk : 0≤k
  · exact (mul_le_mul_of_nonneg_left hh hk).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hl (by omega)).trans (le_max_left _ _)

/-- Signed centered weight used at a genuine pre-wrap candidate. -/
def residueScore (a h u : ℕ) (C : Fin 3 → ℤ) : ℤ :=
  let m : ℤ := a - (Nat.gcd a h : ℤ)
  C 0*(2*(u:ℤ)-m) +
    C 1*(2*((u+h)%a : ℤ)-m) +
    C 2*(2*((u+2*h)%a : ℤ)-m)

def residueScoreUpper (a h u : ℕ) (lo hi : Fin 3 → ℤ) : ℤ :=
  let m : ℤ := a - (Nat.gcd a h : ℤ)
  prodUpper (2*(u:ℤ)-m) (lo 0) (hi 0) +
    prodUpper (2*((u+h)%a : ℤ)-m) (lo 1) (hi 1) +
    prodUpper (2*((u+2*h)%a : ℤ)-m) (lo 2) (hi 2)

private theorem score_le_upper2342 (a h u : ℕ) (C lo hi : Fin 3 → ℤ)
    (hl : ∀ i, lo i≤C i) (hh : ∀ i, C i≤hi i) :
    residueScore a h u C ≤ residueScoreUpper a h u lo hi := by
  unfold residueScore residueScoreUpper
  have h₀ := prod_le_upper2342 (k := 2*(u:ℤ)-(a-(Nat.gcd a h:ℤ))) (hl 0) (hh 0)
  have h₁ := prod_le_upper2342
    (k := 2*((u+h)%a : ℤ)-(a-(Nat.gcd a h:ℤ))) (hl 1) (hh 1)
  have h₂ := prod_le_upper2342
    (k := 2*((u+2*h)%a : ℤ)-(a-(Nat.gcd a h:ℤ))) (hl 2) (hh 2)
  simpa only [mul_comm] using add_le_add (add_le_add h₀ h₁) h₂

private theorem score_eq_triple2342 (a h A Q Z u : ℕ) (C : Fin 3 → ℤ)
    (hA : C 0=A) (hQ : C 1=Q) (hZ : C 2=Z) :
    residueScore a h u C =
      2*(tripleWeight a h A Q Z u : ℤ)
        - ((A:ℤ)+Q+Z)*(a-(Nat.gcd a h:ℤ)) := by
  unfold residueScore tripleWeight
  rw [hA,hQ,hZ]
  push_cast
  ring

/-- V21's three-candidate comparison is uniform over a box of coefficients
with the SAME normalized remainder h. No total of rectangle points or
physical rank is asserted by this arithmetic theorem. -/
theorem fifth_fixed_remainder_box2342 {a h A Q Z u D D₀ : ℕ}
    (hu : u<a) (hD₀ : a≤D₀) (hD : D₀≤D)
    (C lo hi : Fin 3 → ℤ) (hA : C 0=A) (hQ : C 1=Q) (hZ : C 2=Z)
    (hl : ∀ i, lo i≤C i) (hh : ∀ i, C i≤hi i)
    (hg : ∀ j : Fin 3,
      residueScoreUpper a h (wrapPred a (j.val*h)) lo hi+8*(a:ℤ) <
        2*(D₀:ℤ)*((D₀:ℤ)-a)) :
    residueScore a h u C+8*(a:ℤ) < 2*(D:ℤ)*((D:ℤ)-a) := by
  have hlift : 2*(D₀:ℤ)*((D₀:ℤ)-a) ≤ 2*(D:ℤ)*((D:ℤ)-a) := by
    have h₁ : (a:ℤ) ≤ D₀ := by exact_mod_cast hD₀
    have h₂ : (D₀:ℤ) ≤ D := by exact_mod_cast hD
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hstep (j : Fin 3) :
      residueScore a h (wrapPred a (j.val*h)) C+8*(a:ℤ) <
        2*(D:ℤ)*((D:ℤ)-a) :=
    (add_le_add (score_le_upper2342 a h _ C lo hi hl hh) (le_refl _)).trans_lt
      ((hg j).trans_le hlift)
  have t₀ := hstep 0
  have t₁ := hstep 1
  have t₂ := hstep 2
  change residueScore a h (wrapPred a (0*h)) C+8*(a:ℤ) < _ at t₀
  change residueScore a h (wrapPred a (1*h)) C+8*(a:ℤ) < _ at t₁
  change residueScore a h (wrapPred a (2*h)) C+8*(a:ℤ) < _ at t₂
  rw [Nat.zero_mul] at t₀
  rw [Nat.one_mul] at t₁
  have hp := three_residue_peak2320 (h:=h) (A:=A) (Q:=Q) (Z:=Z) hu
  rw [score_eq_triple2342 a h A Q Z _ C hA hQ hZ] at t₀ t₁ t₂ ⊢
  have hcast : (tripleWeight a h A Q Z u : ℤ) ≤
    max (tripleWeight a h A Q Z (wrapPred a 0) : ℤ)
      (max (tripleWeight a h A Q Z (wrapPred a h) : ℤ)
           (tripleWeight a h A Q Z (wrapPred a (2*h)) : ℤ)) := by
    exact_mod_cast hp
  have hmul := mul_le_mul_of_nonneg_left hcast (show (0:ℤ)≤2 by decide)
  simp only [mul_max_of_nonneg _ _ (show (0:ℤ)≤2 by decide)] at hmul
  have hstrict :
      max (2*(tripleWeight a h A Q Z (wrapPred a 0) : ℤ))
        (max (2*(tripleWeight a h A Q Z (wrapPred a h) : ℤ))
             (2*(tripleWeight a h A Q Z (wrapPred a (2*h)) : ℤ))) <
        2*(D:ℤ)*((D:ℤ)-a)+((A:ℤ)+Q+Z)*(a-(Nat.gcd a h:ℤ))-8*(a:ℤ) := by
    exact max_lt_iff.mpr ⟨by linarith only [t₀],max_lt_iff.mpr ⟨by linarith only [t₁],by linarith only [t₂]⟩⟩
  linarith only [hmul.trans_lt hstrict]

#print axioms fifth_fixed_remainder_box2342

end RectangularH3.V21Windows
