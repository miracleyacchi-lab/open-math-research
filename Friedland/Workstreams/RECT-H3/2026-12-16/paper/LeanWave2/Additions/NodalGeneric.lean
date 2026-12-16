import ContactColumns
import Mathlib.Logic.Equiv.Fintype

/-!
# A common open for direct sums of pair annihilators

At each mark require a form annihilating all radial products and both
arms of that mark.  Independence says that no nonzero list of such
forms can sum to zero.  The matrix below encodes these equations without
ever requiring a choice of a basis inside a moving kernel.
-/

namespace RectangularH3.Nodal
open MvPolynomial
noncomputable section

variable {A B R S : Type*} [Fintype A] [Fintype B]

def Ann (x : R → A → ℂ) (y : R → B → ℂ) (p : R) (F : B → A → ℂ) : Prop :=
  (∀ q : R, ∑ j, y q j * (∑ i, x q i * F j i) = 0) ∧
  (∀ i, ∑ j, y p j * F j i = 0) ∧ (∀ j, ∑ i, x p i * F j i = 0)

theorem ann_zero (x : R → A → ℂ) (y : R → B → ℂ) (p : R) : Ann x y p 0 := by
  simp [Ann]

variable [Fintype S]

def Direct (s : S → R) (x : R → A → ℂ) (y : R → B → ℂ) : Prop :=
  ∀ F : S → B → A → ℂ, (∀ t, Ann x y (s t) (F t)) →
    (∀ j i, ∑ t, F t j i = 0) → ∀ t, F t = 0

/-- One witnessed list of marks suffices for every shorter ordered test.
The pair lists may differ at this stage. -/
theorem direct_transport {T U : Type*} [Fintype T] [Fintype U]
    {s : S ↪ R} {x : R → A → ℂ} {y : R → B → ℂ}
    (h : Direct s x y) (e : U ≃ R) (u : T ↪ U)
    (hc : Fintype.card T ≤ Fintype.card S) :
    ∃ x' : U → A → ℂ, ∃ y' : U → B → ℂ, Direct u x' y' := by
  classical
  obtain ⟨f⟩ : Nonempty (T ↪ S) := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ u) (s ∘ f)
    (e.injective.comp u.injective) (s.injective.comp f.injective)
  let θ := e.trans σ
  have he (t : T) : θ (u t) = s (f t) := hσ t
  refine ⟨x ∘ θ, y ∘ θ, ?_⟩
  intro F hF hsum
  let G : S → B → A → ℂ := Function.extend f F 0
  have hg (t : T) : G (f t) = F t := f.injective.extend_apply _ _ _
  have hz (q : S) (hq : q ∉ Set.range f) : G q = 0 :=
    by unfold G; rw [Function.extend_apply' _ _ _ hq]; rfl
  have hgF (q : S) : Ann x y (s q) (G q) := by
    by_cases hq : q ∈ Set.range f
    · obtain ⟨t,rfl⟩ := hq
      rw [hg,← he]
      obtain ⟨hr,ha,hb⟩ := hF t
      refine ⟨?_,ha,hb⟩
      intro p
      obtain ⟨r,rfl⟩ := θ.surjective p
      exact hr r
    · rw [hz q hq]
      exact ann_zero _ _ _
  have hg0 (j : B) (i : A) : ∑ q, G q j i = 0 := by
    refine Eq.trans ?_ (hsum j i)
    symm
    apply Fintype.sum_of_injective f f.injective
    · intro q hq; rw [hz q hq]; rfl
    · intro t; rw [hg]
  intro t
  exact (hg t).symm.trans (h G hgF hg0 (f t))

abbrev Vars (A B R : Type*) := R × (A ⊕ B)
abbrev EqRow (A B R S : Type*) := (B × A) ⊕ (S × (R ⊕ (A ⊕ B)))

variable [DecidableEq A] [DecidableEq B] [DecidableEq S]

def test (s : S → R) :
    Matrix (EqRow A B R S) (S × B × A) (MvPolynomial (Vars A B R) ℂ) :=
  fun u (t,j,i) =>
    match u with
    | .inl (k,l) => if j = k ∧ i = l then 1 else 0
    | .inr (q,v) => if t = q then
      match v with
      | .inl p => X (p,.inr j) * X (p,.inl i)
      | .inr (.inl l) => if i = l then X (s q,.inr j) else 0
      | .inr (.inr k) => if j = k then X (s q,.inl i) else 0
      else 0

theorem test_kernel (s : S → R) (z : Vars A B R → ℂ) (f : S × B × A → ℂ) :
    ((test s).map (eval z)).mulVec f = 0 ↔
      (∀ t, Ann (fun p i => z (p,.inl i)) (fun p j => z (p,.inr j)) (s t)
        (fun j i => f (t,j,i))) ∧ (∀ j i, ∑ t, f (t,j,i) = 0) := by
  have hm (j : B) (i : A) :
      ((test s).map (eval z)).mulVec f (.inl (j,i)) = ∑ t, f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul,
      ite_and]
  have hu (t : S) (p : R) :
      ((test s).map (eval z)).mulVec f (.inr (t,.inl p)) =
      ∑ j, z (p,.inr j) * ∑ i, z (p,.inl i) * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul,
      Finset.mul_sum,mul_assoc]
  have hv (t : S) (i : A) :
      ((test s).map (eval z)).mulVec f (.inr (t,.inr (.inl i))) =
      ∑ j, z (s t,.inr j) * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul]
  have hw (t : S) (j : B) :
      ((test s).map (eval z)).mulVec f (.inr (t,.inr (.inr j))) =
      ∑ i, z (s t,.inl i) * f (t,j,i) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,test,apply_ite,ite_mul]
  constructor
  · intro h
    exact ⟨fun t => ⟨fun p => (hu t p).symm.trans (congrFun h _),
      fun i => (hv t i).symm.trans (congrFun h _),fun j => (hw t j).symm.trans (congrFun h _)⟩,
      fun j i => (hm j i).symm.trans (congrFun h _)⟩
  · rintro ⟨hn,hs⟩
    funext r
    rcases r with ⟨j,i⟩|⟨t,p|i|j⟩
    · exact (hm j i).trans (hs j i)
    · exact (hu t p).trans ((hn t).1 p)
    · exact (hv t i).trans ((hn t).2.1 i)
    · exact (hw t j).trans ((hn t).2.2 j)

theorem test_iff (s : S → R) (z : Vars A B R → ℂ) :
    Function.Injective ((test s).map (eval z)).mulVec ↔
      Direct s (fun p i => z (p,.inl i)) (fun p j => z (p,.inr j)) := by
  constructor
  · intro h F hF hs t
    have he := (test_kernel s z (fun (q,j,i) => F q j i)).mpr ⟨hF,hs⟩
    have hz := h (he.trans (Matrix.mulVec_zero _).symm)
    funext j i
    exact congrFun hz (t,j,i)
  · intro h u v huv
    have he : ((test s).map (eval z)).mulVec (u-v) = 0 := by
      rw [Matrix.mulVec_sub,huv,sub_self]
    obtain ⟨hF,hs⟩ := (test_kernel s z _).mp he
    apply sub_eq_zero.mp
    funext ⟨q,j,i⟩
    exact congrFun (congrFun (h _ hF hs q) j) i

theorem generic_direct [Fintype R] (s : S → R)
    (h : ∃ x : R → A → ℂ, ∃ y : R → B → ℂ, Direct s x y) :
    Contact.Generic (fun z : Vars A B R → ℂ =>
      Direct s (fun p i => z (p,.inl i)) (fun p j => z (p,.inr j))) := by
  classical
  simp_rw [← test_iff]
  apply Contact.generic_injective
  obtain ⟨x,y,hxy⟩ := h
  refine ⟨fun (p,t) => t.elim (x p) (y p), ?_⟩
  rw [test_iff]
  exact hxy

end
#print axioms generic_direct
end RectangularH3.Nodal
