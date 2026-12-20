import SharedSpineActualStaticSupportRankReadback
import SharedSpineActualOutsideSameM

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- The exact Schubert local support dimension is supplied by the
same raw w pivot that was used to extend the outside contact curves.
This reads dimensions in the original quotient (no new quotient model). -/
theorem actual_case3a_support_dimension
    {a b c r : ℕ} {I : Type} [Fintype I]
    {p w : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (N : RawIndex a b c → ℂ)
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (hT : ∀ e v, (TensorProduct.curry T) e ((radialSpan x y).mkQ v) = rawNormal N e v)
    (i : Fin r) (U : Submodule ℂ (Vel a b)) (bU : Basis I ℂ U)
    (hp : finrank ℂ (LinearMap.range (TensorProduct.curry T)) = p)
    (hw : (actual_static_support_restriction N (x i) (y i) (fun j => (bU j).val)).rank = w) :
    let R := radialSpan x y
    let V := LinearMap.range (((R.mkQ.comp (pairDLinear (x i) (y i))).comp U.subtype))
    let P := LinearMap.range (TensorProduct.curry T)
    finrank ℂ (P ⊓ V.dualAnnihilator : Submodule ℂ (Dual ℂ (Pair a b ⧸ R))) + w = p := by
  classical
  dsimp only
  let R := radialSpan x y
  let F := TensorProduct.curry T
  let P := LinearMap.range F
  let D := ((R.mkQ.comp (pairDLinear (x i) (y i))).comp U.subtype)
  let V := LinearMap.range D
  let A := D.dualMap.comp P.subtype
  let B := ((pairDLinear (x i) (y i)).comp U.subtype).dualMap.comp (rawNormal N)
  have hB : A.comp F.rangeRestrict = B := by
    apply LinearMap.ext
    intro e
    apply LinearMap.ext
    intro v
    exact hT e (pairD (x i) v.val.1 (y i) v.val.2)
  have hRank : finrank ℂ (LinearMap.range A) = w := by
    have hh : LinearMap.range (A.comp F.rangeRestrict) = LinearMap.range A := by
      rw [LinearMap.range_comp, F.range_rangeRestrict,Submodule.map_top]
    rw [← hh,hB,← hw]
    exact (actual_static_support_restriction_rank_eq N (x i) (y i) U bU).symm
  have hK : (LinearMap.ker A).map P.subtype = P ⊓ V.dualAnnihilator := by
    ext g
    constructor
    · rintro ⟨q,hq,rfl⟩
      refine ⟨q.property,(Submodule.mem_dualAnnihilator _).mpr ?_⟩
      rintro _ ⟨u,rfl⟩
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hq) u
    · rintro ⟨hg,hh⟩
      refine ⟨⟨g,hg⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
      apply LinearMap.ext
      intro u
      exact (Submodule.mem_dualAnnihilator _).mp hh _ ⟨u,rfl⟩
  change finrank ℂ (P ⊓ V.dualAnnihilator : Submodule ℂ (Dual ℂ (Pair a b ⧸ R))) + w = p
  rw [← hK, Submodule.finrank_map_subtype_eq]
  have hd := LinearMap.finrank_range_add_finrank_ker A
  change finrank ℂ (LinearMap.range A) + finrank ℂ (LinearMap.ker A) = finrank ℂ (LinearMap.range F) at hd
  rw [hRank,hp] at hd
  exact (Nat.add_comm _ _).trans hd

#print axioms actual_case3a_support_dimension
end RectangularH3.SharedSpine.Literal
