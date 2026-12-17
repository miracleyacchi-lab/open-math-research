import MixedContactStationary
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.CharZero.Infinite

/-! Principal genericity on the *one* tuple of literal marks. This
file makes no assertion that the geometric batch minors exist. -/
namespace RectangularH3.FortyEight.Mixed.Fourier129
open MvPolynomial
noncomputable section
variable {r a b c : ℕ}

abbrev Raw (r a b c : ℕ) := Marks r a b c → ℂ
abbrev Poly (r a b c : ℕ) := MvPolynomial (Marks r a b c) ℂ

def Principal (P : Raw r a b c → Prop) : Prop :=
  ∃ p : Poly r a b c, p ≠ 0 ∧ ∀ z, eval z p ≠ 0 → P z

theorem exists_eval_ne_zero (p : Poly r a b c) (hn : p ≠ 0) :
    ∃ z, eval z p ≠ 0 := by
  classical
  by_contra! hc
  apply hn
  exact MvPolynomial.funext (fun z => (hc z).trans (map_zero (eval z)).symm)

theorem Principal.nonempty {P : Raw r a b c → Prop} (h : Principal P) :
    ∃ z, P z := by
  obtain ⟨p, hp, hP⟩ := h
  obtain ⟨z, hz⟩ := exists_eval_ne_zero p hp
  exact ⟨z,hP z hz⟩

theorem Principal.mono {P Q : Raw r a b c → Prop} (h : Principal P)
    (himp : ∀ z, P z → Q z) : Principal Q := by
  obtain ⟨p, hp, hP⟩ := h
  exact ⟨p,hp,fun z hz => himp z (hP z hz)⟩

theorem principal_forall {ι : Type*} [Fintype ι]
    (P : ι → Raw r a b c → Prop) (h : ∀ s, Principal (P s)) :
    Principal (fun z => ∀ s, P s z) := by
  classical
  choose p hp hP using h
  refine ⟨∏ s, p s, Finset.prod_ne_zero_iff.mpr (fun s _ => hp s),?_⟩
  intro z hz s
  rw [map_prod] at hz
  exact hP s z (Finset.prod_ne_zero_iff.mp hz s (Finset.mem_univ s))

section Support
variable {ι : Type*} [DecidableEq ι]
variable (owner : Fin r → ι) (slice : Fin c → ι)

def keep : Marks r a b c → Prop
  | .inl _ => True
  | .inr (i,k) => owner i = slice k

instance keepDec (m : Marks r a b c) : Decidable (keep owner slice m) :=
  match m with
  | .inl _ => isTrue trivial
  | .inr _ => inferInstanceAs (Decidable (_ = _))

/-- Real third coordinates off the chosen supports are zero. Every
pair coordinate is retained, even at a completely dormant owner. -/
def supported (z : Raw r a b c) : Raw r a b c :=
  fun j => if keep owner slice j then z j else 0

theorem supported_off (z : Raw r a b c) (i : Fin r) (k : Fin c)
    (h : owner i ≠ slice k) : supported owner slice z (.inr (i,k)) = 0 := by
  simp [supported,keep,h]

theorem supported_radials (z : Raw r a b c) :
    allRadials (supported owner slice z) = allRadials z := by
  rfl

def restrictPoly (p : Poly r a b c) : Poly r a b c :=
  bind₁ (fun j => if keep owner slice j then X j else 0) p

theorem eval_restrictPoly (z : Raw r a b c) (p : Poly r a b c) :
    eval z (restrictPoly owner slice p) = eval (supported owner slice z) p := by
  unfold restrictPoly
  rw [show eval z = eval₂Hom (RingHom.id ℂ) z from rfl, eval₂Hom_bind₁]
  change eval (fun m => eval z (if keep owner slice m then X m else 0)) p = _
  apply congrArg (fun f => eval f p)
  funext m
  by_cases hm : keep owner slice m <;> simp [supported,hm]

/-- A verified witness for each determinant *after support restriction*
gives one common raw tuple where they are all nonzero. A witness at an
unrestricted tuple is deliberately not enough. -/
theorem simultaneous_supported_minors [Fintype ι]
    (p : ι → Poly r a b c)
    (h : ∀ s, ∃ z, eval (supported owner slice z) (p s) ≠ 0) :
    Principal (fun z => ∀ s, eval (supported owner slice z) (p s) ≠ 0) := by
  apply principal_forall
  intro s
  refine ⟨restrictPoly owner slice (p s),?_,?_⟩
  · obtain ⟨w,hw⟩ := h s
    intro hz
    apply hw
    rw [←eval_restrictPoly, hz, map_zero]
  · intro z hz
    rwa [←eval_restrictPoly]
end Support

#print axioms principal_forall
#print axioms supported_radials
#print axioms simultaneous_supported_minors
end
end RectangularH3.FortyEight.Mixed.Fourier129
