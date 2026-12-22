import X2SameMarkerPhysicalH0Saturation1352
import X2ExceptionalSaturatedK1328

namespace RectangularH3.X2
open RectangularH3.X1 Module Submodule
open scoped Classical
variable {K G I J R : Type*} [Field K] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [∀u,DecidableEq (B u)] [Fintype I] [Fintype J] [Fintype R] [DecidableEq (rawBasic0134 (B:=B))]

/-- The §8.51 exceptional K-bank is read off the very normalized receiver
record consumed by Hall: same donors, core graph, marked slopes, and
exceptional free labels. No assumption p_j≤δ is used. -/
theorem same_marker_exceptional_K1352
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (roster : Finset (rawBasic0134 (B:=B)))
    (a : R ↪ B i) (b : R → B i) (hb : ∀ r,b r ∉ Set.range a)
    (t : J ↪ B i)
    (hs : Function.Injective ((A.donor i).slope ∘ Sum.inl))
    (hv : ∀ l,(A.donor i).speed (.inl l)=(A.donor i).slope (.inl l))
    (hz : ∀ k,(A.donor i).z (.inl (t k))=Pi.basisFun K J k)
    (hw : ∀ r,massStripeW1352 a b r ∈ Submodule.span K (Set.range (A.w i)))
    (hk : Fintype.card I ≤ (roster.filter (fun l => l.1=j)).card)
    (E : Finset (rawBasic0134 (B:=B))) (he : E=roster.filter (fun l => l.1=j))
    (B' : Submodule K (I→K))
    (hB' : B'=Submodule.span K (Set.range (fun l : E => A.freeBasicY l)))
    (L : (Option R→K) →ₗ[K] ((I→K) ⧸ B')) (hL : Function.Surjective L)
    (hColour : ∀ l : B i, B'.mkQ ((A.donor i).y (.inl l)) = L (massStripeY1352 a l)) :
    ∃ s : Finset (rawBasic0134 (B:=B)), s⊆roster ∧ (∀ l∈s,l.1=j) ∧ s.card=Fintype.card I ∧
      finrank K ((I×J→K) ⧸ Submodule.span K (Set.range (A.core i j))) ≤ literalAugProfile0245 A i j s := by
  classical
  subst B'
  have hFull := same_marker_physical_H0_saturation1352
    (D:=A.donor i) (D':=A.donor j)
    (A.w i) (A.wp i) (A.anchor j) (A.w j) (A.wc j) A.freeBasicY E a b hb t hs hv hz hw L hL hColour
  rw [he] at hFull
  apply literal_exceptional_saturated_K_set1328 A i j roster (Fintype.card I) hk _ hFull
  have hf : finrank K (I → K) = Fintype.card I := Module.finrank_fintype_fun_eq_card K
  rw [← hf]
  exact Submodule.finrank_le _

#print axioms same_marker_exceptional_K1352
end RectangularH3.X2
