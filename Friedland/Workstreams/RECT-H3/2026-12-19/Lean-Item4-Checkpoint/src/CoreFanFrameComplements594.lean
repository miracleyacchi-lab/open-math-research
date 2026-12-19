import CoreFanHigherQuotient218
import CoreFanNestedJetSplit589

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

/-- Choose a common finite coordinate chart extending a specified
injective frame. Both left readouts belong to this same basis. -/
theorem matrix_frame_complement594 {Q I D : Type} [Fintype Q] [Fintype I] [Fintype D]
    [DecidableEq Q] [DecidableEq I] [DecidableEq D]
    (F : Matrix Q I ℂ) (hF : Function.Injective F.mulVecLin)
    (hDim : Fintype.card Q=Fintype.card I+Fintype.card D) :
    ∃ (V : Matrix Q D ℂ) (L : Matrix I Q ℂ) (P : Matrix D Q ℂ),
      L*F=1 ∧ P*F=0 ∧ L*V=0 ∧ P*V=1 ∧ F*L+V*P=1 := by
  classical
  obtain ⟨W,eW,hW⟩ := higherQuotientCoordinates218 F.mulVecLin hF
  have hD := higherQuotientDimension218 W eW
  rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,hDim] at hD
  have hd : finrank ℂ W=Fintype.card D := by omega
  let eD := (Module.finBasis ℂ W).equivFun.trans
    (LinearEquiv.funCongrLeft ℂ ℂ ((Fintype.equivFin D).trans (finCongr hd.symm)))
  let e := eW.trans ((LinearEquiv.refl ℂ (I → ℂ)).prodCongr eD)
  have he (v : I → ℂ) : e (F.mulVecLin v)=(v,0) := by
    change (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _) eD) (eW (F.mulVecLin v))=_
    rw [hW]
    simp
  let vl := e.symm.toLinearMap.comp (LinearMap.inr ℂ (I → ℂ) (D → ℂ))
  let ll := (LinearMap.fst ℂ (I → ℂ) (D → ℂ)).comp e.toLinearMap
  let pl := (LinearMap.snd ℂ (I → ℂ) (D → ℂ)).comp e.toLinearMap
  let V := LinearMap.toMatrix' vl
  let L := LinearMap.toMatrix' ll
  let P := LinearMap.toMatrix' pl
  have hV : V.mulVecLin=vl := Matrix.toLin'_toMatrix' vl
  have hL : L.mulVecLin=ll := Matrix.toLin'_toMatrix' ll
  have hP : P.mulVecLin=pl := Matrix.toLin'_toMatrix' pl
  refine ⟨V,L,P,?_,?_,?_,?_,?_⟩
  · apply Matrix.toLin'.injective
    change (L*F).mulVecLin=(1 : Matrix I I ℂ).mulVecLin
    rw [Matrix.mulVecLin_mul,hL,Matrix.mulVecLin_one]
    apply LinearMap.ext
    intro v
    exact congrArg Prod.fst (he v)
  · apply Matrix.toLin'.injective
    change (P*F).mulVecLin=(0 : Matrix D I ℂ).mulVecLin
    rw [Matrix.mulVecLin_mul,hP,Matrix.mulVecLin_zero]
    apply LinearMap.ext
    intro v
    exact congrArg Prod.snd (he v)
  · apply Matrix.toLin'.injective
    change (L*V).mulVecLin=(0 : Matrix I D ℂ).mulVecLin
    rw [Matrix.mulVecLin_mul,hL,hV,Matrix.mulVecLin_zero]
    apply LinearMap.ext
    intro v
    change (e (e.symm (0,v))).1=0
    rw [LinearEquiv.apply_symm_apply]
  · apply Matrix.toLin'.injective
    change (P*V).mulVecLin=(1 : Matrix D D ℂ).mulVecLin
    rw [Matrix.mulVecLin_mul,hP,hV,Matrix.mulVecLin_one]
    apply LinearMap.ext
    intro v
    change (e (e.symm (0,v))).2=v
    rw [LinearEquiv.apply_symm_apply]
  · apply Matrix.toLin'.injective
    change (F*L+V*P).mulVecLin=(1 : Matrix Q Q ℂ).mulVecLin
    rw [Matrix.mulVecLin_add,Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,hL,hP,hV,Matrix.mulVecLin_one]
    apply LinearMap.ext
    intro v
    apply e.injective
    change e (F.mulVecLin (e v).1 + e.symm (0,(e v).2))=e v
    rw [map_add,he,LinearEquiv.apply_symm_apply]
    exact Prod.ext (by simp) (by simp)

#print axioms matrix_frame_complement594
end
end RectangularH3.FortyEight.SmallWide
