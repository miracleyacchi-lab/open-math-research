import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Funext
namespace RectangularH3.SharedSpine
open MvPolynomial Cardinal

theorem polynomial_image_proper_of_card_lt
    {K : Type} [Field K] {S T : Type} [Fintype S] [Fintype T]
    (h : Fintype.card S < Fintype.card T) (f : T → MvPolynomial S K) :
    ∃ P : MvPolynomial T K, P ≠ 0 ∧ ∀ x : S → K, eval (fun t => eval x (f t)) P = 0 := by
  classical
  have hdep : ¬ AlgebraicIndependent K f := by
    intro hi
    have hn := hi.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Cardinal.mk_fintype] at hn
    exact (Nat.not_le_of_lt h) (by exact_mod_cast hn)
  have hni := mt (algebraicIndependent_iff_injective_aeval (R:=K) (x:=f)).mpr hdep
  have hbad : ∃ P : MvPolynomial T K, P ≠ 0 ∧ aeval f P = 0 := by
    by_contra hh
    apply hni
    intro a b hab
    apply sub_eq_zero.mp
    by_contra hne
    exact hh ⟨a - b, hne, by rw [map_sub, hab, sub_self]⟩
  obtain ⟨P,hP,hP0⟩ := hbad
  refine ⟨P,hP,?_⟩
  intro x
  have hx := congrArg (aeval x) hP0
  rw [MvPolynomial.comp_aeval_apply, map_zero] at hx
  exact hx

theorem finite_polynomial_images_proper
    {K : Type} [Field K] {I T : Type} [Fintype I] [Fintype T]
    {S : I → Type} [∀ i,Fintype (S i)]
    (h : ∀ i, Fintype.card (S i) < Fintype.card T)
    (f : ∀ i, T → MvPolynomial (S i) K) :
    ∃ P : MvPolynomial T K, P ≠ 0 ∧
      ∀ (i : I) (x : S i → K), eval (fun t => eval x (f i t)) P = 0 := by
  classical
  choose P hP hvan using fun i => polynomial_image_proper_of_card_lt (h i) (f i)
  refine ⟨∏ i,P i,Finset.prod_ne_zero_iff.mpr (fun i _ => hP i),?_⟩
  intro i x
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hvan i x)
#print axioms finite_polynomial_images_proper
end RectangularH3.SharedSpine
