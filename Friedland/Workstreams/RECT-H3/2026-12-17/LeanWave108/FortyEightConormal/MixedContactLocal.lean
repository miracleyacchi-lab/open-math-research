import MixedContactHessian
import Mathlib.LinearAlgebra.Matrix.Rank
import MixedContactTriple

/-!
# Local Hessian blocks at the actual triple marks

rawJac is a transparent abbreviation of the identical jac28 declaration
in ActualJacobian28; keeping only the display avoids its unrelated terminal
imports. The order of the pair coordinates is preserved in H and D.
-/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial
open scoped Matrix
noncomputable section
variable {r a b c : ℕ}

abbrev rawJac (r a b c : ℕ) :
    Matrix (Fin a × Fin b × Fin c) (Velocity r a b c)
      (MvPolynomial (Marks r a b c) ℂ) :=
  fun (i,j,k) (t,s) => match s with
  | .inl v => if v=i then X (.inl (t,.inr j)) * X (.inr (t,k)) else 0
  | .inr (.inl v) => if v=j then X (.inl (t,.inl i)) * X (.inr (t,k)) else 0
  | .inr (.inr v) => if v=k then X (.inl (t,.inl i)) * X (.inl (t,.inr j)) else 0

abbrev TensorIndex (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev PairIndex (a b : ℕ) := Fin a ⊕ Fin b

theorem triple_conormal (z : Marks r a b c → ℂ)
    (hr : LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i)))
    (hm : ∀ x, Gale.rankC ((rawJac r a b c).map (eval x)) ≤
      Gale.rankC ((rawJac r a b c).map (eval z)))
    (T : TensorIndex a b c → ℂ) (ht : ((rawJac r a b c)ᵀ.map (eval z)).mulVec T = 0)
    (hne : T ≠ 0) :
    ∃ w : TensorIndex a b c → MvPolynomial (Marks r a b c) ℂ,
      eval z ∘ w = T ∧ (∀ x g, eval (x ∘ markAction a b c g) ∘ w = eval x ∘ w) ∧
      (rawJac r a b c)ᵀ.mulVec w = 0 ∧
      ∀ (n : ℕ) (f : Fin n → MvPolynomial (Marks r a b c ⊕ TensorIndex a b c) ℂ),
        (∀ i, eval (Sum.elim z T) (f i) ≠ 0) →
        Contact.Generic (fun x => eval x ∘ w ≠ 0 ∧
          ∀ i, eval (Sum.elim x (eval x ∘ w)) (f i) ≠ 0) := by
  classical
  have hm' (x : Marks r a b c → ℂ) :
      Gale.rankC ((rawJac r a b c)ᵀ.map (eval x)) ≤
      Gale.rankC ((rawJac r a b c)ᵀ.map (eval z)) := by
    change ((rawJac r a b c).map (eval x))ᵀ.rank ≤ ((rawJac r a b c).map (eval z))ᵀ.rank
    rw [Matrix.rank_transpose,Matrix.rank_transpose]
    exact hm x
  refine invariant_conormal _ (@markAction r a b c) ?_ ?_ ?_ z ?_ hm' T ht hne
  · apply Equiv.ext
    intro i
    cases i <;> rfl
  · intro g h
    apply Equiv.ext
    intro i
    cases i <;> rfl
  · intro x g
    refine ⟨velAction a b c g,?_⟩
    rintro ⟨t,s|s|s⟩ ⟨i,j,k⟩ <;>
      simp [rawJac,markAction,velAction,apply_ite] <;> split <;> simp_all
  · intro g hg he
    apply hg
    apply Equiv.ext
    intro i
    apply hr.injective
    change radial (xAt (z ∘ markAction a b c g) i) (yAt (z ∘ markAction a b c g) i) = _
    rw [he]
    rfl

/-- Pair Hessian of the scalar trilinear form with the third mark fixed. -/
def pairH (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) (t : Fin r) :
    Matrix (PairIndex a b) (PairIndex a b) ℂ :=
  fun p q => ∑ l : TensorIndex a b c,
    (match p,q with
      | .inl i,.inr j | .inr j,.inl i =>
        if i=l.1 ∧ j=l.2.1 then z (.inr (t,l.2.2)) else 0
      | _,_ => 0) * T l

/-- Evaluation of the pair tangent in every third-axis coordinate. -/
def pairD (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) (t : Fin r) :
    Matrix (Fin c) (PairIndex a b) ℂ :=
  fun k p => ∑ l : TensorIndex a b c,
    (match p with
      | .inl i => if i=l.1 ∧ k=l.2.2 then yAt z t l.2.1 else 0
      | .inr j => if j=l.2.1 ∧ k=l.2.2 then xAt z t l.1 else 0) * T l

abbrev place (t : Fin r) (s : PairIndex a b ⊕ Fin c) : Marks r a b c :=
  Sum.elim (fun p => .inl (t,p)) (fun k => .inr (t,k)) s

abbrev order (s : PairIndex a b ⊕ Fin c) : Fin a ⊕ Fin b ⊕ Fin c :=
  Equiv.sumAssoc (Fin a) (Fin b) (Fin c) s

abbrev block (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) (t : Fin r) :=
  fromBlocks (pairH z T t) (pairD z T t)ᵀ (pairD z T t) 0

theorem contracted_entry (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (t s : Fin r) (q p : PairIndex a b ⊕ Fin c) :
    contractedJet (rawJac r a b c) z T (place t q) (s,order p) =
      if t = s then block z T t q p else 0 := by
  change (∑ l : TensorIndex a b c,
    eval z (pderiv (place t q) (rawJac r a b c l (s,order p))) * T l) = _
  by_cases h : t = s
  · subst s
    rw [if_pos rfl]
    rcases q with (i|j)|k <;> rcases p with (i'|j')|k' <;>
      simp only [block,pairH,pairD,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
        fromBlocks_apply₂₂,Matrix.transpose_apply,Matrix.zero_apply]
    all_goals
      first | apply Finset.sum_congr rfl | apply Finset.sum_eq_zero
      rintro ⟨l,m,n⟩ _
      simp [rawJac,place,order,xAt,yAt,pderiv_X,Pi.single_apply,apply_ite,ite_and]
    all_goals split_ifs <;> first | rfl | contradiction | try simp
    all_goals intros; subst_vars; contradiction
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    rintro ⟨l,m,n⟩ _
    rcases q with (i|j)|k <;> rcases p with (i'|j')|k' <;>
      simp [rawJac,place,order,pderiv_X,apply_ite,Ne.symm h]

abbrev localPair (u : Velocity r a b c → ℂ) (t : Fin r) (p : PairIndex a b) :=
  u (t,order (.inl p))

abbrev localThird (u : Velocity r a b c → ℂ) (t : Fin r) (k : Fin c) :=
  u (t,order (.inr k))

theorem local_jet (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (u : Velocity r a b c → ℂ) (t : Fin r) (q : PairIndex a b ⊕ Fin c) :
    ((contractedJet (rawJac r a b c) z T) *ᵥ u) (place t q) =
      ((block z T t) *ᵥ (Sum.elim (localPair u t) (localThird u t))) q := by
  unfold mulVec dotProduct
  rw [Fintype.sum_prod_type]
  have he (s : Fin r) :
      (∑ p : Fin a ⊕ Fin b ⊕ Fin c,
        contractedJet (rawJac r a b c) z T (place t q) (s,p) * u (s,p)) =
        ∑ p : PairIndex a b ⊕ Fin c,
          (if t = s then block z T t q p else 0) * u (s,order p) := by
    rw [← Equiv.sum_comp (Equiv.sumAssoc (Fin a) (Fin b) (Fin c))]
    apply Finset.sum_congr rfl
    intro p _
    rw [← show order p = Equiv.sumAssoc (Fin a) (Fin b) (Fin c) p from rfl,contracted_entry]
  simp_rw [he]
  rw [Finset.sum_eq_single t]
  · apply Finset.sum_congr rfl
    intro p _
    rw [if_pos rfl]
    cases p <;> rfl
  · intro s _ h
    simp [Ne.symm h]
  · simp

theorem true_radical (z : Marks r a b c → ℂ)
    (hm : ∀ x, Gale.rankC ((rawJac r a b c).map (eval x)) ≤
      Gale.rankC ((rawJac r a b c).map (eval z)))
    (T : TensorIndex a b c → ℂ) (ht : ((rawJac r a b c)ᵀ.map (eval z)).mulVec T = 0)
    (u : Velocity r a b c → ℂ) (hu : ((rawJac r a b c).map (eval z)).mulVec u = 0)
    (t : Fin r) :
    pairD z T t *ᵥ localPair u t = 0 ∧
      ∀ η, pairD z T t *ᵥ η = 0 → η ⬝ᵥ (pairH z T t *ᵥ localPair u t) = 0 := by
  apply (project_radical _ _ _).mp
  refine ⟨localThird u t,?_⟩
  funext q
  exact (local_jet z T u t q).symm.trans (congrFun (true_jet _ _ hm T ht u hu) (place t q))

#print axioms triple_conormal
#print axioms contracted_entry
#print axioms local_jet
#print axioms true_radical
end
end RectangularH3.FortyEight.Mixed
