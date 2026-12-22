import X2LiteralYProjection2033

namespace RectangularH3.X2
open RectangularH3.X1 Matrix

variable {K G I I' J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)]

/-- Change only the receiver's first-factor output basis: label order,
all indicial slopes, the third vectors, and the literal mark coefficients
are fixed. -/
def X2RawReceiver0134.yProject2033
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (P : (I → K) →ₗ[K] (I' → K)) :
    X2RawReceiver0134 K G I' J B Q T W WP WC :=
  ⟨fun u => (A.donor u).project P LinearMap.id,A.w,A.wp,A.wc,A.anchor⟩

theorem x2_core_y_rows2033
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (P : (I → K) →ₗ[K] (I' → K)) (i j : G) :
    (A.yProject2033 P).core i j = (x2YRows2033 P) ∘ A.core i j := by
  funext l
  rcases l with l|l <;> cases l <;>
    simp only [Function.comp_apply,X2RawReceiver0134.core,X2RawReceiver0134.yProject2033,
      literalCoreColumn0134,primaryColumn0134,secondaryColumn0134,
      x2_ordinary_y_rows2033,x2_primary_y_rows2033,x2_secondary_y_rows2033]
  rfl

variable [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)] [∀ u,Fintype (W u)]
variable [∀ u,Fintype (WP u)] [∀ u,Fintype (WC u)] [Fintype J]

/-- Preserve the absolute physical profile rank under the alignment.
This includes all third basis copies of every chosen basic mark. -/
theorem x2_literal_profile_y_rank2033
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (P : (I → K) →ₗ[K] (I' → K)) (hP : Function.Injective P)
    (i j : G) (s : Finset (rawBasic0134 (B:=B))) :
    (augmentedFreeThird0134 ((A.yProject2033 P).core i j)
      (A.yProject2033 P).freeBasicY s).rank =
    (augmentedFreeThird0134 (A.core i j) A.freeBasicY s).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
  have hCol :
    (augmentedFreeThird0134 ((A.yProject2033 P).core i j) (A.yProject2033 P).freeBasicY s).col =
      (x2YRows2033 P) ∘ (augmentedFreeThird0134 (A.core i j) A.freeBasicY s).col := by
    funext c
    rcases c with c|⟨l,k⟩
    · exact congrFun (x2_core_y_rows2033 A P i j) c
    · funext r
      change P (A.freeBasicY l.val) r.1 * Pi.basisFun K J k r.2 =
        P (fun a => A.freeBasicY l.val a * Pi.basisFun K J k r.2) r.1
      have he : (fun a => A.freeBasicY l.val a * Pi.basisFun K J k r.2) =
          (Pi.basisFun K J k r.2) • A.freeBasicY l.val := by
        funext a
        exact mul_comm _ _
      rw [he,map_smul]
      exact mul_comm _ _
  rw [hCol,Set.range_comp,← Submodule.map_span]
  exact (Submodule.equivMapOfInjective _ (x2_y_rows_inj2033 P hP) _).finrank_eq.symm

#print axioms x2_core_y_rows2033
#print axioms x2_literal_profile_y_rank2033
end RectangularH3.X2
