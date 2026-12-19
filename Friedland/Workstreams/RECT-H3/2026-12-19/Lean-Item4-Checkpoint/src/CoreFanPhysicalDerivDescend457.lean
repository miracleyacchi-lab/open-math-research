import Mathlib.RingTheory.Derivation.Basic

namespace RectangularH3.FortyEight.SmallWide
noncomputable section
variable {C A L : Type*} [CommRing C] [CommRing A] [CommRing L]
  [Algebra C A] [Algebra C L]

/-- Descend an L-valued derivation through a surjective algebra map.
Unlike liftOfSurjective, the initial derivation takes values in the
target field, as needed for the derivative assigned to a root. -/
theorem physical_deriv_descends457
    (f : A →ₐ[C] L) (hf : Function.Surjective f)
    (d : A →ₗ[C] L)
    (h1 : d 1 = 0)
    (hProd : ∀ x y, d (x*y) = f x*d y+f y*d x)
    (hKer : ∀ x, f x=0 → d x=0) :
    ∃ e : Derivation C L L, ∀ x, e (f x)=d x := by
  classical
  let s := Function.surjInv hf
  have hs : Function.RightInverse s f := Function.rightInverse_surjInv hf
  have hEq (x y : A) (h : f x=f y) : d x=d y :=
    sub_eq_zero.mp (by simpa only [map_sub] using hKer (x-y) (by rw [map_sub,h,sub_self]))
  let e : Derivation C L L :=
    { toLinearMap :=
        { toFun := fun x => d (s x)
          map_add' := by
            intro x y
            rw [← map_add]
            apply hEq
            rw [hs,map_add,hs,hs]
          map_smul' := by
            intro c x
            rw [RingHom.id_apply, ← map_smul]
            apply hEq
            rw [hs,map_smul,hs] }
      map_one_eq_zero' := by
        change d (s 1)=0
        rw [hEq (s 1) 1 (by rw [hs,map_one]),h1]
      leibniz' := by
        intro x y
        change d (s (x*y)) = x*d (s y)+y*d (s x)
        rw [hEq (s (x*y)) (s x*s y) (by rw [hs,map_mul,hs,hs]),hProd,hs,hs] }
  exact ⟨e,fun x => hEq _ x (hs (f x))⟩

#print axioms physical_deriv_descends457
end
end RectangularH3.FortyEight.SmallWide
