import NodalGeneric

/-! Common rank-open tests for prescribed linear relations among actual
marked bilinear annihilators. The coefficients may have arbitrary finite
support (one row is the previous direct sum; two rows permit one pivot). -/
namespace RectangularH3.Gale
open Nodal MvPolynomial
noncomputable section

variable {A B R S J : Type*} [Fintype A] [Fintype B] [Fintype S]

def GaleDirect (s : S → R) (L : J → S → ℂ) (x : R → A → ℂ) (y : R → B → ℂ) : Prop :=
  ∀ F : S → B → A → ℂ, (∀ t, Ann x y (s t) (F t)) →
    (∀ r j i, ∑ t, L r t * F t j i = 0) → ∀ t, F t = 0

abbrev GaleRow (A B R S J : Type*) := (J × B × A) ⊕ (S × (R ⊕ (A ⊕ B)))

variable [DecidableEq A] [DecidableEq B] [DecidableEq S]

def test (s : S → R) (L : J → S → ℂ) :
    Matrix (GaleRow A B R S J) (S × B × A) (MvPolynomial (Vars A B R) ℂ) :=
  fun u (t,j,i) =>
    match u with
    | .inl (r,k,l) => if j = k ∧ i = l then C (L r t) else 0
    | .inr (q,v) => if t = q then
      match v with
      | .inl p => X (p,.inr j) * X (p,.inl i)
      | .inr (.inl l) => if i = l then X (s q,.inr j) else 0
      | .inr (.inr k) => if j = k then X (s q,.inl i) else 0
      else 0

theorem test_kernel (s : S → R) (L : J → S → ℂ) (z : Vars A B R → ℂ) (f : S × B × A → ℂ) :
    ((test s L).map (eval z)).mulVec f = 0 ↔
      (∀ t, Ann (fun p i => z (p,.inl i)) (fun p j => z (p,.inr j)) (s t)
        (fun j i => f (t,j,i))) ∧ (∀ r j i, ∑ t, L r t * f (t,j,i) = 0) := by
  have hm (r : J) (j : B) (i : A) :
      ((test s L).map (eval z)).mulVec f (.inl (r,j,i)) = ∑ t, L r t * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul,
      ite_and]
  have hu (t : S) (p : R) :
      ((test s L).map (eval z)).mulVec f (.inr (t,.inl p)) =
      ∑ j, z (p,.inr j) * ∑ i, z (p,.inl i) * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul,
      Finset.mul_sum,mul_assoc]
  have hv (t : S) (i : A) :
      ((test s L).map (eval z)).mulVec f (.inr (t,.inr (.inl i))) =
      ∑ j, z (s t,.inr j) * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul]
  have hw (t : S) (j : B) :
      ((test s L).map (eval z)).mulVec f (.inr (t,.inr (.inr j))) =
      ∑ i, z (s t,.inl i) * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul]
  constructor
  · intro h
    exact ⟨fun t => ⟨fun p => (hu t p).symm.trans (congrFun h _),
      fun i => (hv t i).symm.trans (congrFun h _),fun j => (hw t j).symm.trans (congrFun h _)⟩,
      fun r j i => (hm r j i).symm.trans (congrFun h _)⟩
  · rintro ⟨hn,hs⟩
    funext r
    rcases r with ⟨r,j,i⟩|⟨t,p|i|j⟩
    · exact (hm r j i).trans (hs r j i)
    · exact (hu t p).trans ((hn t).1 p)
    · exact (hv t i).trans ((hn t).2.1 i)
    · exact (hw t j).trans ((hn t).2.2 j)

theorem test_iff (s : S → R) (L : J → S → ℂ) (z : Vars A B R → ℂ) :
    Function.Injective ((test s L).map (eval z)).mulVec ↔
      GaleDirect s L (fun p i => z (p,.inl i)) (fun p j => z (p,.inr j)) := by
  constructor
  · intro h F hF hs t
    have he := (test_kernel s L z (fun (q,j,i) => F q j i)).mpr ⟨hF,hs⟩
    have hz := h (he.trans (Matrix.mulVec_zero _).symm)
    funext j i
    exact congrFun hz (t,j,i)
  · intro h u v huv
    have he : ((test s L).map (eval z)).mulVec (u-v) = 0 := by
      rw [Matrix.mulVec_sub,huv,sub_self]
    obtain ⟨hF,hs⟩ := (test_kernel s L z _).mp he
    apply sub_eq_zero.mp
    funext ⟨q,j,i⟩
    exact congrFun (congrFun (h _ hF hs q) j) i

theorem generic_gale [Fintype R] [Fintype J] (s : S → R) (L : J → S → ℂ)
    (h : ∃ x : R → A → ℂ, ∃ y : R → B → ℂ, GaleDirect s L x y) :
    Contact.Generic (fun z : Vars A B R → ℂ =>
      GaleDirect s L (fun p i => z (p,.inl i)) (fun p j => z (p,.inr j))) := by
  classical
  simp_rw [← test_iff]
  apply Contact.generic_injective
  obtain ⟨x,y,hxy⟩ := h
  refine ⟨fun (p,t) => t.elim (x p) (y p), ?_⟩
  rw [test_iff]
  exact hxy

end
#print axioms generic_gale
end RectangularH3.Gale
