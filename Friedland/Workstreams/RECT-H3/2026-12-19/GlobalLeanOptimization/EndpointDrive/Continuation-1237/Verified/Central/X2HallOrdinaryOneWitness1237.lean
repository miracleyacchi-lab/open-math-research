import X2OrdinaryFullFree0245

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I J : Type*} [Field K] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- Supply the ordinary saturated face of the V24 X.1/X.2 Hall envelope on
the same physical H₀. With the exact owner-count profile already established,
only one spanning K-set is needed for an ordinary owner. It is not necessary
to construct all projected K-minors independently. The result asserts the
actual full-free rank, not projection rank for the replacement labels. -/
theorem literal_hall_ordinary_face_of_one1237
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j u : G) (roster s t : Finset (rawBasic0134 (B:=B)))
    (hs : s ⊆ roster) (ht : t ⊆ roster)
    (hsOwn : ∀ l ∈ s, l.1=u)
    (hcap : s.card ≤ ownerCounts0113 Sigma.fst t u)
    (f : (G→ℕ)→ℤ)
    (hProfile : ∀ b,b⊆roster → (literalAugProfile0245 A i j b : ℤ) =
      f (ownerCounts0113 Sigma.fst b))
    (hSpans : Function.Surjective (Fintype.linearCombination K (fun l : s => A.freeBasicY l))) :
    finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))) ≤
      literalAugProfile0245 A i j t := by
  classical
  let T := t.filter (fun l => l.1=u)
  change s.card ≤ T.card at hcap
  obtain ⟨r,hr,hcard⟩ := Finset.exists_subset_card_eq hcap
  have hrt : r⊆t := hr.trans (Finset.filter_subset _ _)
  have hrOwn : ∀ l ∈ r, l.1=u := fun l hl => (Finset.mem_filter.mp (hr hl)).2
  have hc : ownerCounts0113 Sigma.fst s = ownerCounts0113 Sigma.fst r := by
    funext v
    change (s.filter (fun l => l.1=v)).card = (r.filter (fun l => l.1=v)).card
    by_cases hv : v=u
    · subst v
      rw [Finset.filter_true_of_mem hsOwn, Finset.filter_true_of_mem hrOwn,hcard]
    · have emp (b : Finset (rawBasic0134 (B:=B))) (hb : ∀ l ∈ b, l.1=u) :
          b.filter (fun l => l.1=v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hl
        exact hv (he.symm.trans (hb l hm))
      rw [emp s hsOwn,emp r hrOwn]
  have hprof : (literalAugProfile0245 A i j s : ℤ) = literalAugProfile0245 A i j r := by
    rw [show (literalAugProfile0245 A i j s : ℤ) = f (ownerCounts0113 Sigma.fst s) from hProfile s hs,
      hc, ← hProfile r (hrt.trans ht)]
  have hsat := literal_ordinary_profile_saturates0245 A i j s s le_rfl hSpans
  rw [← hsat]
  have hsatr : literalAugProfile0245 A i j s = literalAugProfile0245 A i j r := by exact_mod_cast hprof
  rw [hsatr, literal_profile_quotient_read0245, literal_profile_quotient_read0245]
  exact Submodule.finrank_mono (Finset.sup_mono hrt)

#print axioms literal_hall_ordinary_face_of_one1237
end RectangularH3.X2
