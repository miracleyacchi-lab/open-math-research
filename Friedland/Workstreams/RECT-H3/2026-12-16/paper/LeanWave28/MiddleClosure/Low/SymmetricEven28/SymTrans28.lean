import A4ManyH
import A4ManyG

namespace RectangularH3.OneSided.Many.Symmetric
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P A C : Type*} [Fintype P] [DecidableEq P]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

def tilted (a b e : A) (s : Option P → ℂ) (v : SharedVar P → ℂ) (z : ℂ)
    (j : Labels P m) : A :=
  a+s (forget j) • b + sharedV v (forget j) • (z • e)

def Extra (F : Probes ℂ A (P → ℂ) C) (e : A) (g : P → Fin m) (s : Option P → ℂ)
    (v : SharedVar P → ℂ) (Z : Labels P m → C) : Prop :=
  ∀ d i, markThird (mask g d v) s i (fun p => F e (pAxis p) (Z (pick d i)))=0

theorem honest_extra (F : Probes ℂ A (P → ℂ) C) {a b e : A} {g : P → Fin m}
    {s : Option P → ℂ} (hs : Function.Injective s)
    {v : SharedVar P → ℂ} {Z : Labels P m → C} {z : ℂ} (hz : z≠0)
    (h : Annihilates F (tilted a b e s v z) (middle g v) Z) :
    Extra F e g s v Z := by
  intro d i
  have sy : ∑ j, (1:ℂ) • sharedRel (mask g d v) j=0 := by
    funext p
    simpa [Finset.sum_apply] using shared_relation (mask g d v) p
  have H := honest_velocity F hs
    (restrict_mask F (g0:=z • e) (h0:=a) (h1:=b) (s:=s) (v:=v) h d)
    (fun _ => 1) sy i
  apply mul_left_cancel₀ hz
  rw [mul_zero]
  unfold markThird
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans H
  rw [←sub_smul]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,Function.comp_apply]
  rw [swap_apply F e]
  ring

theorem untilted (F : Probes ℂ A (P → ℂ) C) {a b e : A} {g : P → Fin m}
    {s : Option P → ℂ} {v : SharedVar P → ℂ} {Z : Labels P m → C}
    (h : Annihilates F (tilted a b e s v 0) (middle g v) Z) :
    Annihilates F (fun j => a+s (forget j) • b) (middle g v) Z := by
  have eqv : tilted (m:=m) a b e s v 0 = (fun j => a+s (forget j) • b) := by
    funext j
    simp only [tilted,zero_smul,smul_zero,add_zero]
  rwa [eqv] at h

#print axioms honest_extra
#print axioms untilted
end
end RectangularH3.OneSided.Many.Symmetric
