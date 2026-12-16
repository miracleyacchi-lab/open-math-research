import A4TwinMark
import HConormal

/-! Split the single linear dependency into two relations on the same
ordinary slots.  Only the two new dependent labels share their slope. -/
namespace RectangularH3.OneSided.Twin
open scoped BigOperators
noncomputable section
variable {P A C : Type*} [Fintype P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

abbrev Labels (P : Type*) := P ⊕ Fin 2

def forget : Labels P → Option P := Sum.elim some (fun _ => none)
def pick (d : Fin 2) : Option P → Labels P := fun j => j.elim (.inr d) Sum.inl
def middle (g : P → Fin 2) (v : SharedVar P → ℂ) : Labels P → P → ℂ :=
  Sum.elim (sharedY v) (fun d => sharedRel (mask g d v) none)

omit [Fintype P] in
theorem forget_pick (d : Fin 2) (i : Option P) : forget (pick d i) = i := by cases i <;> rfl

theorem mask_some (g : P → Fin 2) (d : Fin 2) (v : SharedVar P → ℂ) (i : P) :
    sharedRel (mask g d v) (some i) = if g i=d then sharedY v i else 0 := by
  funext p
  by_cases h : g i=d <;> simp [sharedRel,sharedY,mask,h]

omit [Fintype P] in
theorem mask_voice (g : P → Fin 2) (d : Fin 2) (v : SharedVar P → ℂ) :
    sharedV (mask g d v) = sharedV v := rfl

theorem mask_total (g : P → Fin 2) (v : SharedVar P → ℂ) :
    middle g v (.inr 0) + middle g v (.inr 1) = sharedRel v none := by
  funext p
  change -(∑ i, sharedY (mask g 0 v) i p) + -(∑ i, sharedY (mask g 1 v) i p) =
    -(∑ i, sharedY v i p)
  rw [← neg_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hx : g i = 0 ∨ g i = 1 := by omega
  rcases hx with h | h <;> simp [sharedY,mask,h]

theorem restrict_mask (F : Probes ℂ A (P → ℂ) C)
    {g0 h0 h1 : A} {s : Option P → ℂ} {v : SharedVar P → ℂ} {g : P → Fin 2}
    {Z : Labels P → C}
    (aJ : Annihilates F (fun j => h0+s (forget j) • h1+sharedV v (forget j) • g0)
      (middle g v) Z) (d : Fin 2) :
    Annihilates F (fun j => h0+s j • h1+sharedV (mask g d v) j • g0)
      (sharedRel (mask g d v)) (Z ∘ pick d) := by
  refine ⟨?_,?_,?_⟩
  · intro j x
    cases j with
    | none => exact aJ.armA (.inr d) x
    | some i =>
      rw [mask_some]
      split
      · exact aJ.armA (.inl i) x
      · simp
  · intro j x
    simpa only [forget_pick,mask_voice,Function.comp_apply] using aJ.armB (pick d j) x
  · intro j x
    cases j with
    | none => exact aJ.armC (.inr d) x
    | some i =>
      rw [mask_some]
      split
      · exact aJ.armC (.inl i) x
      · simp

theorem span_free (v : SharedVar P → ℂ)
    (hv : Submodule.span ℂ (Set.range (sharedRel v)) = ⊤) :
    Submodule.span ℂ (Set.range (sharedY v)) = ⊤ := by
  let H := Submodule.span ℂ (Set.range (sharedY v))
  have h (i : P) : sharedY v i ∈ H := Submodule.subset_span ⟨i,rfl⟩
  apply top_unique
  conv_lhs => rw [← hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  cases j with
  | some i => exact h i
  | none =>
    have he : sharedRel v none = -(∑ i, sharedY v i) := by
      funext p; simp [sharedRel,Finset.sum_apply]
    rw [he]
    exact H.neg_mem (H.sum_mem (fun i _ => h i))

#print axioms restrict_mask
#print axioms span_free
end
end RectangularH3.OneSided.Twin
