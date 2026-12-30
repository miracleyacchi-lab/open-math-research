import QRGroupedRowEliminationV3_2039

/- From the genuine group-specific available coordinates and ONE common
   actual receiver tuple, obtain all original projected group rows. The
   unit directions must actually lie in the projected correction range;
   no arbitrary independent quotient coefficients are assumed. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K U G P D H:Type*} [Field K]
variable [Fintype U] [Fintype H]
variable [DecidableEq G] [DecidableEq D]

def qrGroupUnit2039 (g:G) (d:D):Matrix G D K :=
  fun i j=>if i=g ∧ j=d then 1 else 0

def qrGroupCorrLin2039 (Q:Matrix G U K) (C:H→Matrix (U⊕G) D K):
    (H→K) →ₗ[K] Matrix G D K where
  toFun l:=qrGroupSum2039 Q (∑ h,l h • C h)
  map_add' l m:=by
    ext g d
    simp only [qrGroupSum2039, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Pi.add_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,mul_add]
    ring
  map_smul' z l:=by
    ext g d
    simp only [qrGroupSum2039, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    have inner (i:U⊕G):(∑h:H,z*l h*C h i d)=z*(∑h:H,l h*C h i d):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    simp_rw [inner]
    have outer:(∑u:U,Q g u*(z*(∑h:H,l h*C h (.inl u) d)))=
        z*(∑u:U,Q g u*(∑h:H,l h*C h (.inl u) d)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [outer,mul_add]


#print axioms qrGroupCorrLin2039
end
end RectangularH3.FBOriginalV24
