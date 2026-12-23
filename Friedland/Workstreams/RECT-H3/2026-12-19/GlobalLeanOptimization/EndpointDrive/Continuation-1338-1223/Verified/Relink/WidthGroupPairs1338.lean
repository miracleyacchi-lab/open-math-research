import WidthExceptionArithmetic1302
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.WidthStep
open scoped BigOperators

/-- V24 §5.5: enumerate every original endpoint exactly once, grouped
by consecutive blocks, and join the two half-lists at equal positions.
No edge joins endpoints belonging to the same group. -/
theorem group_half_endpoints1338 {n m : ℕ} (d : Fin n→ℕ)
    (hSum : ∑ i,d i=2*m) (hCap : ∀ i,d i≤m) :
    ∃ f g : Fin m→(i : Fin n) × Fin (d i),
      Function.Bijective (Sum.elim f g) ∧ ∀ e,(f e).1≠(g e).1 := by
  classical
  let P : ((i : Fin n) × Fin (d i)) ≃ Fin (m+m) :=
    finSigmaFinEquiv.trans (finCongr (by omega))
  let F : Fin m ⊕ Fin m ≃ ((i : Fin n) × Fin (d i)) :=
    finSumFinEquiv.trans P.symm
  let f : Fin m→((i : Fin n) × Fin (d i)) := fun e=>F (.inl e)
  let g : Fin m→((i : Fin n) × Fin (d i)) := fun e=>F (.inr e)
  have hB : Function.Bijective (Sum.elim f g) := by
    convert F.bijective using 1
    funext x
    cases x <;> rfl
  refine ⟨f,g,hB,?_⟩
  intro e h
  have hF : (finSigmaFinEquiv (f e) : ℕ)=e.val := by
    have hf : P (f e)=Fin.castAdd m e := by
      simp [f,F]
    exact congrArg Fin.val hf
  have hG : (finSigmaFinEquiv (g e) : ℕ)=m+e.val := by
    have hg : P (g e)=Fin.natAdd m e := by
      simp [g,F]
    exact congrArg Fin.val hg
  rw [finSigmaFinEquiv_apply] at hF hG
  let I := f e
  let J := g e
  have hI := I.2.isLt
  have hJ := J.2.isLt
  change I.1=J.1 at h
  change (∑ i : Fin I.1, d (Fin.castLE I.1.2.le i))+I.2.val=e.val at hF
  change (∑ i : Fin J.1, d (Fin.castLE J.1.2.le i))+J.2.val=m+e.val at hG
  have hP : (∑ i : Fin I.1, d (Fin.castLE I.1.2.le i))=
      ∑ i : Fin J.1, d (Fin.castLE J.1.2.le i) := by rw [h]
  rw [←hP] at hG
  have hD : d J.1≤m := hCap _
  omega

/-- A genuine edge incidence has exactly one occurrence at either endpoint.
This exact degree count is invariant under reordering of the endpoint
list, rather than merely an upper or lower bound. -/
theorem paired_endpoint_degree1338 {S A E : Type*} [Fintype S] [Fintype E] [DecidableEq A]
    (owner : S→A) (f g : E→S)
    (hB : Function.Bijective (Sum.elim f g)) (hN : ∀ e,owner (f e)≠owner (g e))
    (i : A) :
    Fintype.card {e : E // i=owner (f e) ∨ i=owner (g e)} =
      Fintype.card {x : S // i=owner x} := by
  classical
  let P : E⊕E ≃ S := Equiv.ofBijective (Sum.elim f g) hB
  let pick : {e : E // i=owner (f e)∨i=owner (g e)}→{x : S // i=owner x} :=
    fun e=>if h : i=owner (f e.val) then ⟨f e.val,h⟩ else
      ⟨g e.val,e.property.resolve_left h⟩
  refine Fintype.card_congr (Equiv.ofBijective pick ⟨?_,?_⟩)
  · intro e e' h
    apply Subtype.ext
    have hval : (pick e).val=(pick e').val := congrArg Subtype.val h
    have hp (z : {e : E // i=owner (f e)∨i=owner (g e)}) (hz : i=owner (f z.val)) :
        (pick z).val=f z.val := by simp [pick,hz]
    have hn (z : {e : E // i=owner (f e)∨i=owner (g e)}) (hz : ¬i=owner (f z.val)) :
        (pick z).val=g z.val := by simp [pick,hz]
    by_cases h1 : i=owner (f e.val)
    · by_cases h2 : i=owner (f e'.val)
      · rw [hp e h1,hp e' h2] at hval
        exact Sum.inl.inj (P.injective hval)
      · rw [hp e h1,hn e' h2] at hval
        have hF : P (.inl e.val)=P (.inr e'.val) := hval
        exact False.elim (Sum.inl_ne_inr (P.injective hF))
    · by_cases h2 : i=owner (f e'.val)
      · rw [hn e h1,hp e' h2] at hval
        have hF : P (.inr e.val)=P (.inl e'.val) := hval
        exact False.elim (Sum.inr_ne_inl (P.injective hF))
      · rw [hn e h1,hn e' h2] at hval
        exact Sum.inr.inj (P.injective hval)
  · intro x
    let y := P.symm x.val
    have hP : P y=x.val := P.apply_symm_apply _
    rcases hy : y with e|e
    · have hF : f e=x.val := by simpa [P,hy] using hP
      have h1 : i=owner (f e) := hF ▸ x.property
      refine ⟨⟨e,Or.inl h1⟩,Subtype.ext ?_⟩
      simp [pick,h1,hF]
    · have hG : g e=x.val := by simpa [P,hy] using hP
      have h2 : i=owner (g e) := hG ▸ x.property
      have h1 : ¬i=owner (f e) := fun h=>hN e (h.symm.trans h2)
      refine ⟨⟨e,Or.inr h2⟩,Subtype.ext ?_⟩
      simp [pick,h1,hG]

#print axioms group_half_endpoints1338
#print axioms paired_endpoint_degree1338
end RectangularH3.WidthStep
