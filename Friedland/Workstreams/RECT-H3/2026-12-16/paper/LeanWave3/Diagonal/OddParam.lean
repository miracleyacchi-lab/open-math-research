import OddJoint
import OddGlue
namespace RectangularH3.ShortJoint
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {A B C O N V : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype O] [Fintype N]
abbrev LC (A B C O N : Type*) := ((O ⊕ N) × A) ⊕ ((O × B) ⊕ (O × C))
def lm (x : O → A → MvPolynomial V ℂ) (y : O ⊕ N → B → MvPolynomial V ℂ)
    (z : O ⊕ N → C → MvPolynomial V ℂ) :
    Matrix (A × B × C) (LC A B C O N) (MvPolynomial V ℂ) :=
  by classical
     exact fun (i,j,l) k => match k with
     | .inl (t,i') => if i'=i then y t j * z t l else 0
     | .inr (.inl (t,j')) => if j'=j then x t i * z (.inl t) l else 0
     | .inr (.inr (t,l')) => if l'=l then x t i * y (.inl t) j else 0
def ev (p : V → ℂ) (x : A → B → MvPolynomial V ℂ) : A → B → ℂ := fun i j => eval p (x i j)
theorem lm_act (x : O → A → MvPolynomial V ℂ) (y : O ⊕ N → B → MvPolynomial V ℂ)
    (z : O ⊕ N → C → MvPolynomial V ℂ) (p : V → ℂ) (q : LC A B C O N → ℂ)
    (i : A) (j : B) (l : C) :
    ((lm x y z).map (eval p)).mulVec q (i,j,l) =
      (∑ t, q (.inl (t,i)) * (ev p y t j * ev p z t l)) +
      (∑ t, (ev p x t i * (q (.inr (.inl (t,j))) * ev p z (.inl t) l) +
        ev p x t i * (ev p y (.inl t) j * q (.inr (.inr (t,l)))))) := by
  classical
  change (∑ k : LC A B C O N, eval p (lm x y z (i,j,l) k) * q k) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,lm,apply_ite,map_mul,map_zero,ite_mul,zero_mul,
    Fintype.sum_ite_eq',ev,Finset.sum_add_distrib]
  simp only [mul_comm,mul_left_comm]
theorem lm_iff (x : O → A → MvPolynomial V ℂ) (y : O ⊕ N → B → MvPolynomial V ℂ)
    (z : O ⊕ N → C → MvPolynomial V ℂ) (p : V → ℂ) :
    LocalSpan (ev p x) (ev p y) (ev p z) ↔ Function.Surjective ((lm x y z).map (eval p)).mulVec := by
  constructor
  · intro h T
    obtain ⟨u,v,w,h⟩ := h (fun i j l => T (i,j,l))
    refine ⟨fun k => match k with
      | .inl (t,i) => u t i
      | .inr (.inl (t,j)) => v t j
      | .inr (.inr (t,l)) => w t l,?_⟩
    funext ⟨i,j,l⟩
    rw [lm_act]
    exact (h i j l).symm
  · intro h T
    obtain ⟨q,hq⟩ := h (fun (i,j,l) => T i j l)
    refine ⟨fun t i => q (.inl (t,i)),fun t j => q (.inr (.inl (t,j))),
      fun t l => q (.inr (.inr (t,l))),?_⟩
    intro i j l
    exact (congrFun hq (i,j,l)).symm.trans (lm_act x y z p q i j l)

theorem lm_joint {P : Type} [Fintype P]
    (x : O → A → MvPolynomial V ℂ) (q : N → P → MvPolynomial V ℂ)
    (y : O ⊕ N → B → MvPolynomial V ℂ) (z : O ⊕ N → C → MvPolynomial V ℂ)
    (ha : ∃ p, LocalSpan (ev p x) (ev p y) (ev p z))
    (hb : ∃ p, LocalSpan (ev p q) (swapLabels (ev p y)) (swapLabels (ev p z))) :
    ∃ p, LocalSpan (ev p x) (ev p y) (ev p z) ∧
      LocalSpan (ev p q) (swapLabels (ev p y)) (swapLabels (ev p z)) := by
  let I : Bool → Type _ | false => A × B × C | true => P × B × C
  let J : Bool → Type _ | false => LC A B C O N | true => LC P B C N O
  let (s : Bool) : Fintype (I s) := match s with
    | false => inferInstanceAs (Fintype (A × B × C))
    | true => inferInstanceAs (Fintype (P × B × C))
  let (s : Bool) : Fintype (J s) := match s with
    | false => inferInstanceAs (Fintype (LC A B C O N))
    | true => inferInstanceAs (Fintype (LC P B C N O))
  let M (s : Bool) : Matrix (I s) (J s) (MvPolynomial V ℂ) := match s with
    | false => lm x y z
    | true => lm q (swapLabels y) (swapLabels z)
  have hh (s : Bool) : ∃ p, Function.Surjective ((M s).map (eval p)).mulVec := by
    cases s
    · obtain ⟨p,h⟩ := ha
      exact ⟨p,(lm_iff x y z p).mp h⟩
    · obtain ⟨p,h⟩ := hb
      exact ⟨p,(lm_iff q (swapLabels y) (swapLabels z) p).mp h⟩
  obtain ⟨p,hp⟩ := simultaneous_dep M hh
  exact ⟨p, (lm_iff x y z p).mpr (hp false),
    (lm_iff q (swapLabels y) (swapLabels z) p).mpr (hp true)⟩

#print axioms lm_joint
#print axioms lm_iff
end
end RectangularH3.ShortJoint
