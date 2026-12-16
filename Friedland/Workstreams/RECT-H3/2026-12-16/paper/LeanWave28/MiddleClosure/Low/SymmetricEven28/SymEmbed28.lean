import SymRadial28

/-!
The test plane can use a rectangular middle frame: extend its relation data
by silent labels, and cut away any prescribed opposite radial coordinates.
The divided-difference equations restrict literally, not by a dimension count.
-/
namespace RectangularH3.OneSided.Many.Symmetric
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P T : Type*} [Fintype P] [Fintype T]

def inc : Option P → Option (P ⊕ T) := Option.map Sum.inl

theorem inc_inj : Function.Injective (inc (P:=P) (T:=T)) := by
  rintro (_|p) (_|q) h <;> simp_all [inc]

def padY (a : P → ℂ) (v : SharedVar P → ℂ) : P ⊕ T → P ⊕ T → ℂ
  | .inl p,.inl q => sharedY v p q * a q
  | _,_ => 0

def padV (v : SharedVar P → ℂ) : Option (P ⊕ T) → ℂ
  | none => sharedV v none
  | some (.inl p) => sharedV v (some p)
  | some (.inr _) => 0

def pad (a : P → ℂ) (v : SharedVar P → ℂ) : SharedVar (P ⊕ T) → ℂ :=
  Sum.elim (fun r => padY a v r.1 r.2) (padV v)

def project (a : P → ℂ) (f : P ⊕ T → ℂ) : P → ℂ := fun p => a p*f (.inl p)

variable (g : P ⊕ T → Fin m) (d : Fin m)
    (a : P → ℂ) (v : SharedVar P → ℂ) (f : P ⊕ T → ℂ)

theorem mask_pad :
    mask g d (pad a v) = pad a (mask (g ∘ Sum.inl) d v) := by
  funext r
  rcases r with ⟨p|t,q|u⟩|j
  · change (if g (.inl p)=d then sharedY v p q*a q else 0) =
      (if g (.inl p)=d then sharedY v p q else 0)*a q
    rw [ite_mul,zero_mul]
  · change (if _ then (0:ℂ) else 0) = 0
    exact ite_self _
  · change (if _ then (0:ℂ) else 0) = 0
    exact ite_self _
  · change (if _ then (0:ℂ) else 0) = 0
    exact ite_self _
  · rcases j with _|p|t <;> rfl

theorem first_pad (i : P) :
    markFirst (pad a v) (some (.inl i)) f = markFirst v (some i) (project a f) := by
  unfold markFirst sharedDot
  rw [Fintype.sum_sum_type]
  change (∑ p, sharedY v i p*a p*f (.inl p)) + (∑ t : T, 0*f (.inr t)) = _
  simp only [mul_assoc,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem first_extra (t : T) : markFirst (pad a v) (some (.inr t)) f=0 := by
  unfold markFirst sharedDot
  apply Finset.sum_eq_zero
  rintro (p|u) _ <;> exact zero_mul _

theorem neg_mark {Q : Type*} [Fintype Q] (w : SharedVar Q → ℂ) (z : Q → ℂ) :
    markFirst w none z=-(∑ j : Q, markFirst w (some j) z) := by
  unfold markFirst sharedDot
  simp only [sharedRel,Option.elim_none,Option.elim_some,neg_mul,Finset.sum_mul,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem third_pad (s : Option (P ⊕ T) → ℂ) (i : P) :
    markThird (pad a v) s (some (.inl i)) f =
      markThird v (s ∘ inc) (some i) (project a f) := by
  have hs : markFirst (pad a v) none f = markFirst v none (project a f) := by
    rw [neg_mark,neg_mark v,Fintype.sum_sum_type]
    simp only [first_pad,first_extra,Finset.sum_const_zero,add_zero]
  let r := some (Sum.inl i : P ⊕ T)
  change (∑ j, (sharedV (pad a v) j-sharedV (pad a v) r)/(s j-s r)*markFirst (pad a v) j f) =
     (∑ j, (sharedV v j - sharedV v (some i))/((s ∘ inc) j-(s ∘ inc) (some i))*markFirst v j (project a f))
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_sum_type]
  simp only [hs,first_pad,first_extra,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

#print axioms mask_pad
#print axioms first_pad
#print axioms third_pad
end
end RectangularH3.OneSided.Many.Symmetric
