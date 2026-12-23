import EvenDivisorLineBudget1405
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix

/-- The actual previous-point count in §6.160. The precise hypotheses
are the simultaneous ordinary row span on each ceil(k/2)-subset
and independence of all at-most-l subsets of the third-factor points.
The line's bad set is counted once, and the good third-factor span
is used in the dimension bound of the current solution space. -/
theorem common_line_previous_point_bound1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {k n l N : ℕ} (hk:0<k)
    (D : Submodule ℂ (V →ₗ[ℂ] (Fin k→ℂ)))
    (hV:Module.finrank ℂ V=l)
    (θ : Fin k→ℂ) (i : Fin k) (hi:θ i≠0)
    (hline : ∀ (F : D) x,∃ c : ℂ,F.val x=c • θ)
    (P Q : W →ₗ[ℂ] (Fin k→ℂ)) (z:Fin n→V) (y:Fin n→W)
    (hTests : ∀ (F : D) j,dotProduct (F.val (z j)) (P (y j))=0 ∧
      dotProduct (F.val (z j)) (Q (y j))=0)
    (hSpan : ∀ T:Finset (Fin n), T.card=(k+1)/2 →
      ∀ u:Fin k→ℂ, (∀ j∈T,dotProduct u (P (y j))=0 ∧ dotProduct u (Q (y j))=0) → u=0)
    (hGP : ∀ T:Finset (Fin n), T.card≤l → LinearIndependent ℂ (fun j:T=>z j.val))
    (hN : l+(k-1)/2≤n+N) :
    Module.finrank ℂ D≤N := by
  classical
  let bad := Finset.univ.filter (fun j:Fin n=> dotProduct θ (P (y j))=0 ∧ dotProduct θ (Q (y j))=0)
  let good := (Finset.univ : Finset (Fin n)) \ bad
  have hb : bad.card≤(k-1)/2 := by
    by_contra! h
    have hc:(k+1)/2≤bad.card := by omega
    obtain ⟨T,hsub,hcard⟩:=Finset.exists_subset_card_eq hc
    have hz:=hSpan T hcard θ (by intro j hj;exact (Finset.mem_filter.mp (hsub hj)).2)
    exact hi (congrFun hz i)
  have hcount : good.card+bad.card=n := by
    change ((Finset.univ : Finset (Fin n)) \ bad).card+bad.card=n
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad)]
    have hle:=Finset.card_le_card (Finset.subset_univ bad)
    simp only [Finset.card_univ,Fintype.card_fin] at hle ⊢
    omega
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq (min_le_right l good.card)
  let S := Submodule.span ℂ (z '' (↑T : Set (Fin n)))
  have hg : ∀ j∈T,dotProduct θ (P (y j))≠0 ∨ dotProduct θ (Q (y j))≠0 := by
    intro j hj
    have hh := (Finset.mem_sdiff.mp (hT hj)).2
    apply not_and_or.mp
    intro h
    exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)
  have hzero := common_line_zero_on_good1405 D θ hline P Q z y hTests T hg
  have hdim := common_line_dimension1405 D θ i hi hline S hzero
  have hS : Module.finrank ℂ S = T.card := by
    have he := finrank_span_eq_card (hGP T (by rw [hcard];exact min_le_left _ _))
    have hr : Set.range (fun j:T=>z j.val)=z '' (↑T : Set (Fin n)) := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨j.val,j.property,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨⟨j,hj⟩,rfl⟩
    rw [hr] at he
    simpa [S] using he
  rw [hV,hS,hcard] at hdim
  omega
#print axioms common_line_previous_point_bound1405
end RectangularH3.EvenDivisor
