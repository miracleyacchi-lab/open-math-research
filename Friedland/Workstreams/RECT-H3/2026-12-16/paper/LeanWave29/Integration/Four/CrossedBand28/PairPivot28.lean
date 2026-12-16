import PairTests28
import Mathlib.Logic.Equiv.Fintype

/-! The target's ordinary identity chart may use an arbitrary column
permutation. Match a source tail injection to a section of the target
colouring. This frees the two planes to have unrelated colours and remainders. -/
namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
variable {m d : ℕ} {P T : Type*} [Fintype P] [DecidableEq P]

def permBase (π : Equiv.Perm P) : SharedVar P → ℂ :=
  Sum.elim (fun r => pAxis (π r.1) r.2) (fun _ => 0)

theorem perm_rel (π : Equiv.Perm P) (G : P → Fin d) (j : Labels P d) (p : P) :
    middle G (permBase π) j (π p) = middle G base j p := by
  cases j with
  | inl i =>
    change pAxis (π i) (π p)=pAxis i p
    simp only [pAxis,π.injective.eq_iff]
  | inr i =>
    change -(∑ q, if G q=i then pAxis (π q) (π p) else 0) =
      -(∑ q, if G q=i then pAxis q p else 0)
    simp only [pAxis,π.injective.eq_iff]

theorem perm_radial (π : Equiv.Perm P) (G : P → Fin d) (lam : Option P → ℂ) (f h : P → ℂ)
    (H : Radial G lam (permBase π) f h) : Radial G lam base (f ∘ π) (h ∘ π) := by
  have hd (j : Labels P d) (y : P → ℂ) :
      sharedDot (middle G base j) (y ∘ π)=sharedDot (middle G (permBase π) j) y := by
    unfold sharedDot
    simpa only [perm_rel,Function.comp_apply] using Equiv.sum_comp π (fun p => middle G (permBase π) j p*y p)
  intro j
  rw [hd,hd]
  exact H j

def Local (g : P → Fin m) (tag : Tags m P) (k : Bucket m) (tail : T → P)
    (s : Option P → ℂ) (lam : P → ℂ) (v : SharedVar P → ℂ) : Prop :=
  ∀ f h : P → ℂ, (∀ p, f p=-(lam p*h p)) →
    Tests g tag k s v f h → ∀ p ∉ Set.range tail, h p=0

theorem lock_of_local [Finite T] (g : P → Fin m) (G : P → Fin d) (tag : Tags m P) (k : Bucket m)
    (tail : T ↪ P) (idx : T ↪ Fin d) (hG : Function.Surjective G)
    (s lam : Option P → ℂ) (hl : Function.Injective lam)
    (test : ∀ l : P → ℂ, Function.Injective l → ∃ v, Local g tag k tail s l v) :
    ∃ v w, Lock g G tag k s lam v w := by
  classical
  obtain ⟨r,hr⟩ := hG.hasRightInverse
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (r ∘ idx) tail
    (hr.injective.comp idx.injective) tail.injective
  let l := fun p => lam (some (π.symm p))
  have hi : Function.Injective l := hl.comp ((Option.some_injective P).comp π.symm.injective)
  obtain ⟨v,hv⟩ := test l hi
  refine ⟨v,permBase π,?_⟩
  intro f h H ht
  have H' := perm_radial π G lam f h H
  have hf (p : P) : f p=-(l p*h p) := by
    simpa only [l,Function.comp_apply,Equiv.apply_symm_apply] using ordinary G lam _ _ H' (π.symm p)
  have hz := hv f h hf ht
  obtain ⟨hf',hh'⟩ := radial_kills G lam hl r hr _ _ H' (by
    intro p hp
    apply hz (π p)
    rintro ⟨t,ht⟩
    exact hp ⟨idx t,π.injective ((hπ t).trans ht)⟩)
  exact ⟨funext fun p => by simpa using congrFun hf' (π.symm p),
    funext fun p => by simpa using congrFun hh' (π.symm p)⟩

#print axioms perm_radial
#print axioms lock_of_local
end
end RectangularH3.OneSided.Many.Pair
