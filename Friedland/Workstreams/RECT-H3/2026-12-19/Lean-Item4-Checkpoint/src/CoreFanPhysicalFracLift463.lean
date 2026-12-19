import CoreFanPhysicalFracRule462
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

namespace RectangularH3.FortyEight.SmallWide
noncomputable section
open LinearMap

/-- Elementary localization of a fraction-field-valued derivation. -/
theorem physical_frac_deriv_lift463 {C R K : Type*}
    [Field C] [CommRing R] [IsDomain R] [Field K]
    [Algebra C R] [Algebra C K] [Algebra R K] [IsScalarTower C R K] [IsFractionRing R K]
    (d : Derivation C R K) :
    ∃ E : Derivation C K K, ∀ a : R, E (algebraMap R K a)=d a := by
  classical
  let f := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  have prod (a b : R) : d (a*b) = f a*d b+f b*d a := by
    simpa only [Algebra.smul_def] using d.leibniz a b
  choose a b hb hrep using fun x : K => IsFractionRing.div_surjective R x
  have H (x : K) : f (b x) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hb x)
  let V (r s : R) : K := (f s*d r-f r*d s)/(f s)^2
  let F (x : K) := V (a x) (b x)
  have Hrep (x : K) : f (a x)/f (b x)=x := hrep x
  have HV (r s : R) (hs : f s≠0) : F (f r/f s)=V r s :=
    physical_frac_deriv_well_defined462 f hf d prod _ _ _ _ (H _) hs (Hrep _)
  have hF (r : R) : F (f r)=d r := by
    have h := HV r 1 (by simp [f])
    simpa [f,V] using h
  have hAdd (x y : K) : F (x+y)=F x+F y := by
    have hEq : f (a x*b y+a y*b x)/f (b x*b y)=x+y := by
      rw [← congrArg₂ (·+·) (Hrep x) (Hrep y)]
      simp only [map_add,map_mul]
      field_simp [H x,H y]
    rw [← hEq,HV _ _ (by rw [map_mul]; exact mul_ne_zero (H x) (H y))]
    dsimp [F,V]
    simp only [map_add,map_mul,prod]
    field_simp [H x,H y]
    ring
  have hMul (x y : K) : F (x*y)=x*F y+y*F x := by
    have hEq : f (a x*a y)/f (b x*b y)=x*y := by
      rw [← congrArg₂ (·*·) (Hrep x) (Hrep y)]
      simp only [map_mul,mul_div_mul_comm]
    rw [← hEq,HV _ _ (by rw [map_mul]; exact mul_ne_zero (H x) (H y))]
    -- Read the scalar coefficients of the product rule at the same fractions.
    have hx : x = f (a x)/f (b x) := (Hrep x).symm
    have hy : y = f (a y)/f (b y) := (Hrep y).symm
    rw [congrArg₂ (fun u v => u*F y+v*F x) hx hy]
    dsimp [F,V]
    simp only [prod,map_mul]
    field_simp [H x,H y]
    ring
  let E : Derivation C K K :=
    { toLinearMap :=
        { toFun := F
          map_add' := hAdd
          map_smul' := by
            intro c x
            have hc : F (algebraMap C K c)=0 := by
              rw [IsScalarTower.algebraMap_apply C R K]
              change F (f (algebraMap C R c)) = 0
              rw [hF]
              exact d.map_algebraMap c
            simp only [RingHom.id_apply,Algebra.smul_def,hMul,hc,mul_zero,add_zero] }
      map_one_eq_zero' := by change F 1=0; simpa [f] using hF 1
      leibniz' := by
        intro x y
        change F (x*y) = x * F y + y * F x
        exact hMul x y }
  exact ⟨E,hF⟩

#print axioms physical_frac_deriv_lift463
end
end RectangularH3.FortyEight.SmallWide
