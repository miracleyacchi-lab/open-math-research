import ThirdG9LiteralStarMatrix1104
import Mathlib.Data.Setoid.Basic

namespace RectangularH3.ThirdG9
open MvPolynomial
noncomputable section

/-- Physical donor/receiver arms, with original mark indices and group
labels retained. A mark can occur in several edges: the roster does not
assume independent copies of a shared mark. -/
structure G9TaggedMatch {r : ℕ} (a b : ℕ) (S G : Type*)
    (group : Fin r → G) (order : Fin r → ℕ) where
  earlier : S → Fin r
  later : S → Fin r
  axis : S → Fin a ⊕ Fin b
  earlier_lt : ∀ s, order (earlier s) < order (later s)
  sameGroup : ∀ s, group (earlier s) = group (later s)

variable {a b c r : ℕ} {S G : Type*} {group : Fin r → G} {order : Fin r → ℕ}

/-- Right-axis differentiation identifies only the corresponding left
coordinates, not the two original physical marks. -/
def G9TaggedMatch.xEdge (M : G9TaggedMatch a b S G group order) (i j : Fin r) : Prop :=
  ∃ s k, M.axis s = Sum.inr k ∧ M.earlier s = i ∧ M.later s = j

/-- Left-axis differentiation identifies only the corresponding right coordinates. -/
def G9TaggedMatch.yEdge (M : G9TaggedMatch a b S G group order) (i j : Fin r) : Prop :=
  ∃ s k, M.axis s = Sum.inl k ∧ M.earlier s = i ∧ M.later s = j

abbrev G9TaggedMatch.XLabel (M : G9TaggedMatch a b S G group order) :=
  Quotient (Relation.EqvGen.setoid M.xEdge)

abbrev G9TaggedMatch.YLabel (M : G9TaggedMatch a b S G group order) :=
  Quotient (Relation.EqvGen.setoid M.yEdge)

def G9TaggedMatch.xLabel (M : G9TaggedMatch a b S G group order) (i : Fin r) : M.XLabel :=
  Quotient.mk _ i

def G9TaggedMatch.yLabel (M : G9TaggedMatch a b S G group order) (i : Fin r) : M.YLabel :=
  Quotient.mk _ i

private theorem lift_edge_coordinates {P V : Type*} (E : P → P → Prop) (f : P → V)
    (hf : ∀ i j, E i j → f i = f j) :
    ∃! g : Quotient (Relation.EqvGen.setoid E) → V, ∀ i, g (Quotient.mk _ i) = f i := by
  have liftLaw (i j : P) (h : Relation.EqvGen E i j) : f i = f j := by
    induction h with
    | rel i j hj => exact hf i j hj
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let g : Quotient (Relation.EqvGen.setoid E) → V :=
    Quotient.lift f (fun i j h => liftLaw i j h)
  refine ⟨g,fun _ => rfl,?_⟩
  intro k hk
  funext q
  refine Quotient.inductionOn q ?_
  intro j
  exact hk j

/-- The matched coordinate parameter space is exact: all admissible shared
centers arise uniquely from these independent label classes. It introduces
no constraint beyond the equalities forced by the oriented mark edges. -/
theorem g9_x_matched_coordinates_exact (M : G9TaggedMatch a b S G group order)
    (x : Fin r → Fin a → ℂ)
    (hx : ∀ s k, M.axis s = Sum.inr k → x (M.earlier s) = x (M.later s)) :
    ∃! f : M.XLabel → Fin a → ℂ, ∀ i, f (M.xLabel i) = x i :=
  lift_edge_coordinates M.xEdge x (by
    intro i j h
    obtain ⟨s,k,hk,rfl,rfl⟩ := h
    exact hx s k hk)

theorem g9_y_matched_coordinates_exact (M : G9TaggedMatch a b S G group order)
    (y : Fin r → Fin b → ℂ)
    (hy : ∀ s k, M.axis s = Sum.inl k → y (M.earlier s) = y (M.later s)) :
    ∃! f : M.YLabel → Fin b → ℂ, ∀ i, f (M.yLabel i) = y i :=
  lift_edge_coordinates M.yEdge y (by
    intro i j h
    obtain ⟨s,k,hk,rfl,rfl⟩ := h
    exact hy s k hk)

/-- Synthesizes the actual pair of old arms for every routed star. In
particular no point equality, separate arm matching, or normalization
factorization is left as an input. -/
def g9_tagged_match_pick (M : G9TaggedMatch a b S G group order)
    (u : M.XLabel → Fin a → ℂ) (v : M.YLabel → Fin b → ℂ)
    (z : G → Fin c → ℂ) (s : S) :
    G9LiteralStarPick (u ∘ M.xLabel) (v ∘ M.yLabel) (z ∘ group) order where
  earlier := M.earlier s
  later := M.later s
  axis := M.axis s
  precedes := M.earlier_lt s
  sameBase := congrArg z (M.sameGroup s)
  sameOpposite := by
    change match M.axis s with
      | .inl _ => v (M.yLabel (M.earlier s)) = v (M.yLabel (M.later s))
      | .inr _ => u (M.xLabel (M.earlier s)) = u (M.xLabel (M.later s))
    cases h : M.axis s with
    | inl k =>
        apply congrArg v
        exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨s,k,h,rfl,rfl⟩)
    | inr k =>
        apply congrArg u
        exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨s,k,h,rfl,rfl⟩)

/-- The matrix that the separate G8/G2 rank argument must check, with
its matching fixed by actual mark, direction, and group labels. -/
def g9_tagged_match_matrix (M : G9TaggedMatch a b S G group order)
    (u : M.XLabel → Fin a → ℂ) (v : M.YLabel → Fin b → ℂ)
    (z : G → Fin c → ℂ) (extra : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r ⊕ S) (MvPolynomial Unit ℂ) :=
  g9LiteralStarMatrix (u ∘ M.xLabel) (v ∘ M.yLabel) (z ∘ group) extra order
    (g9_tagged_match_pick M u v z)

theorem grid_of_g9_tagged_match_rank [Fintype S]
    (M : G9TaggedMatch a b S G group order)
    (u : M.XLabel → Fin a → ℂ) (v : M.YLabel → Fin b → ℂ)
    (z : G → Fin c → ℂ) (extra : Fin r → Fin c → ℂ)
    (h : Function.Surjective ((g9_tagged_match_matrix M u v z extra).map (eval fun _ => 0)).mulVec) :
    GridSpan a b c r :=
  grid_of_g9_literal_star_matrix (u ∘ M.xLabel) (v ∘ M.yLabel) (z ∘ group) extra order
    (g9_tagged_match_pick M u v z) h

#print axioms g9_x_matched_coordinates_exact
#print axioms g9_y_matched_coordinates_exact
#print axioms g9_tagged_match_pick
#print axioms grid_of_g9_tagged_match_rank
end
end RectangularH3.ThirdG9
