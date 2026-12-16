import A4ManyTransfer

/-!
The symmetric two-plane route. At a coordinate chart on the opposite
plane, a colour's dependent radial equation recovers the unique column
reserved for that colour. No generic-pencil surjectivity is assumed.
-/
namespace RectangularH3.OneSided.Many.Symmetric
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

def Radial (g : P → Fin m) (s : Option P → ℂ) (v : SharedVar P → ℂ)
    (f h : P → ℂ) : Prop :=
  ∀ j, sharedDot (middle g v j) f+s (forget j)*sharedDot (middle g v j) h=0

def base : SharedVar P → ℂ := Sum.elim (fun z => pAxis z.1 z.2) (fun _ => 0)

theorem ordinary (g : P → Fin m) (s : Option P → ℂ) (f h : P → ℂ)
    (H : Radial g s base f h) (p : P) : f p = -(s (some p)*h p) := by
  have HH := H (.inl p)
  change sharedDot (pAxis p) f+s (some p)*sharedDot (pAxis p) h=0 at HH
  simpa [sharedDot,pAxis,ite_mul] using eq_neg_of_add_eq_zero_left HH

theorem neg_col (g : P → Fin m) (d : Fin m) (p : P) :
    middle g base (.inr d) p = -(if g p=d then 1 else 0) := by
  change -(∑ q : P, if g q=d then pAxis q p else 0)=_
  rw [Finset.sum_eq_single p]
  · simp [pAxis]
  · intro q _ h
    simp [pAxis,Ne.symm h]
  · simp

theorem radial_kills (g : P → Fin m) (s : Option P → ℂ) (hs : Function.Injective s)
    (r : Fin m → P) (hr : ∀ i, g (r i)=i) (f h : P → ℂ)
    (H : Radial g s base f h) (ha : ∀ p ∉ Set.range r, h p=0) :
    f=0 ∧ h=0 := by
  have hf := ordinary g s f h H
  have hu (d : Fin m) (z : P → ℂ) (hz : ∀ p ∉ Set.range r, z p=0) :
      sharedDot (middle g base (.inr d)) z = -z (r d) := by
    unfold sharedDot
    rw [Finset.sum_eq_single (r d)]
    · rw [neg_col,hr,if_pos rfl,neg_mul,one_mul]
    · intro p _ hp
      by_cases he : p ∈ Set.range r
      · obtain ⟨i,rfl⟩ := he
        rw [neg_col,hr,if_neg (fun e => hp (congrArg r e)),neg_zero,zero_mul]
      · rw [hz p he,mul_zero]
    · simp
  have hf0 (p : P) (hp : p ∉ Set.range r) : f p=0 := by rw [hf,ha p hp,mul_zero,neg_zero]
  have hz : h=0 := by
    funext p
    by_cases he : p ∈ Set.range r
    · obtain ⟨d,rfl⟩ := he
      have h0 := H (.inr d)
      change _+ s none * _=0 at h0
      rw [hu d f hf0,hu d h ha,hf,neg_neg,mul_neg,←sub_eq_add_neg,←sub_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left
        (sub_ne_zero.mpr (fun e => by cases hs e))
    · exact ha p he
  exact ⟨by funext p; simp only [hf,hz,Pi.zero_apply,mul_zero,neg_zero],hz⟩

#print axioms ordinary
#print axioms neg_col
#print axioms radial_kills
end
end RectangularH3.OneSided.Many.Symmetric
