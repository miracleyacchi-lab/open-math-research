import X2ActualNormalizedReceiver0203
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.X2
open LinearMap

variable {K N R F : Type*} [Field K]

/-- Select the normalization against the already constructed *physical*
receiver quotient P. It fixes the native marked frame J; the quotient
coordinate of the split is literally P, not a new quotient with the same
dimension. -/
theorem x2_actual_receiver_split1521
    (J : (F → K) →ₗ[K] (N → K)) (P : (N → K) →ₗ[K] (R → K))
    (hJ : Function.Injective J) (hP : Function.Surjective P)
    (hK : P.ker = LinearMap.range J) :
    ∃ S : (N → K) ≃ₗ[K] (F → K) × (R → K),
      Function.Bijective (frameTop0203 S J) ∧ (∀ x,(S x).2=P x) := by
  obtain ⟨L,hL⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  have hl (x : F → K) : L (J x) = x := LinearMap.congr_fun hL x
  let m := L.prod P
  have hm : Function.Bijective m := by
    constructor
    · intro x y hxy
      have hpx : P x = P y := congrArg Prod.snd hxy
      have hlx : L x = L y := congrArg Prod.fst hxy
      have hdiff : x-y ∈ P.ker := by
        change P (x-y)=0
        rw [P.map_sub,hpx,sub_self]
      obtain ⟨q,hq⟩ : x-y ∈ LinearMap.range J := hK ▸ hdiff
      have hq0 : q = 0 := by
        rw [← hl q,hq,L.map_sub,hlx,sub_self]
      apply sub_eq_zero.mp
      rw [← hq,hq0,J.map_zero]
    · rintro ⟨x,y⟩
      obtain ⟨z,hz⟩ := hP y
      refine ⟨z + J (x-L z),Prod.ext ?_ ?_⟩
      · change L (z+J (x-L z))=x
        rw [L.map_add,hl,add_sub_cancel]
      · change P (z+J (x-L z))=y
        have hj : J (x-L z) ∈ P.ker :=
          hK.symm ▸ (show J (x-L z) ∈ LinearMap.range J from ⟨_,rfl⟩)
        rw [P.map_add,hz,hj,add_zero]
  let S := LinearEquiv.ofBijective m hm
  refine ⟨S,?_ ,fun _ => rfl⟩
  have ht : frameTop0203 S J = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact hl x
  rw [ht]
  exact Function.bijective_id

#print axioms x2_actual_receiver_split1521
end RectangularH3.X2
