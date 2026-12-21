import G29OneTargetLocal

namespace RectangularH3.G29OneTarget
noncomputable section

/-- The x-direction ordinary column contributes its own coefficient at u.
The divided-difference span contributes only on the other labels of A. -/
def groupCoefficients {F J : Type*} [Semiring F] {W : Submodule F (J → F)}
    (A : Set J) (u : J) (p : F × W) (j : J) : F := by
  classical
  exact if j=u then p.1 else if j∈A then p.2.1 j else 0

theorem group_coefficients_injective {F J : Type*} [Semiring F]
    (W : Submodule F (J → F)) (A : Set J) (u : J)
    (hr : Function.Injective
      (fun w : W => fun j : {v : J // v ∈ A ∧ v ≠ u} => w.1 j.1)) :
    Function.Injective (groupCoefficients (W := W) A u) := by
  classical
  intro a b h
  apply Prod.ext
  · have he := congrFun h u
    simpa [groupCoefficients] using he
  · apply hr
    funext j
    have he := congrFun h j.1
    simpa [groupCoefficients, j.2.1, j.2.2] using he

/-- A zero-extended row supported off the selected coordinate set is
detected by the complementary full-column-rank linear map. -/
theorem kernel_restrict_injective {F J V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (T : (J → F) →ₗ[F] V) (S : Set J)
    (hoff : ∀ a : J → F, (∀ j ∈ S, a j = 0) → T a = 0 → a = 0) :
    Function.Injective (fun w : T.ker => fun j : S => w.1 j.1) := by
  intro a b h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply hoff
  · intro j hj
    exact sub_eq_zero.mpr (congrFun h ⟨j,hj⟩)
  · rw [map_sub, LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2, sub_zero]

#print axioms group_coefficients_injective
#print axioms kernel_restrict_injective
end
end RectangularH3.G29OneTarget
