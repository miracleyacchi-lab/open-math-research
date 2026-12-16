import CoreOpenG59
import QuotientG59
import BudgetG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {a b c r : ℕ}
theorem full_of_easy_graph (ha : 2 ≤ a)
    (e : Fin r → Bool → Fin a) (he : ∀ t, e t false ≠ e t true)
    (hd : ∀ i : Fin a, b-Fintype.card (Inc r e i)+(c-Fintype.card (Inc r e i)) ≤ a-2)
    (h : ComplexSpan a b c r) :
    ComplexSpan a (b+2) (c+2) (r+a) := by
  classical
  have hg : Contact.Generic (fun p : FullPar a b c r → ℂ =>
      Function.Surjective (polyQ.map (eval p)).mulVec) := by
    apply Contact.generic_surjective polyQ
    obtain ⟨p,hp⟩ := (quotient_open e ha he hd).nonempty
    refine ⟨specialise e p,?_⟩
    intro T
    have hf : (fun i q => T (i,q)) ∈ qSpace e p := by rw [hp]; trivial
    exact qSpace_image e p _ hf
  obtain ⟨p,hq,hc⟩ := (Contact.Generic.and hg (core_generic h)).nonempty
  have hh := full_from_Q_core p hq hc
  let B : ExtendedB b ≃ Fin (b+2) := Fintype.equivFinOfCardEq (by simp [ExtendedB])
  let C' : ExtendedC c ≃ Fin (c+2) := Fintype.equivFinOfCardEq (by simp [ExtendedC])
  let J : Lbl r a ≃ Fin (r+a) := Fintype.equivFinOfCardEq (by simp [Lbl])
  refine ⟨fun t i => eval p (fullX (J.symm t) i),
    fun t j => eval p (fullY (J.symm t) (B.symm j)),
    fun t l => eval p (fullZ (J.symm t) (C'.symm l)),?_⟩
  intro T
  obtain ⟨q,hq⟩ := hh (fun (i,j,l) => T i (B j) (C' l))
  refine ⟨fun t i => q (J.symm t,.inl i),
    fun t j => q (J.symm t,.inr (.inl (B.symm j))),
    fun t l => q (J.symm t,.inr (.inr (C'.symm l))),?_⟩
  intro i j l
  rw [← Equiv.sum_comp J]
  have hh := congrFun hq (i,B.symm j,C'.symm l)
  rw [trueJac_act] at hh
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hh.symm

theorem easy_width_two (ha : 2 ≤ a) (hbc : b ≤ c) (hu : c-b ≤ a-2)
    (hb : b+c ≤ 2*(2*r/a)+(a-2)) (h : ComplexSpan a b c r) :
    ComplexSpan a (b+2) (c+2) (r+a) := by
  let hp : 0<a := by omega
  apply full_of_easy_graph ha (ShortEdges.edge a r hp) (ShortEdges.edge_loopless ha) _ h
  intro i
  classical
  have hh := ShortEdges.balanced_edge_count (r:=r) i
  change Fintype.card (Inc r (ShortEdges.edge a r hp) i) = _ at hh
  rw [hh]
  apply easy_deficit hbc hu hb
  unfold ShortEdges.width
  omega

#print axioms easy_width_two
end
end RectangularH3.G59
