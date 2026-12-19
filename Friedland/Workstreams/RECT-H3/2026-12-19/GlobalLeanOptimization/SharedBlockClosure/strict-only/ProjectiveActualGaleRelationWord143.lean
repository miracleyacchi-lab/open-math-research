import ProjectiveThirdQuotient130
import ProjectiveSupportMotion133
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K H R V A : Type*} [Field K] [Fintype H] [Fintype R]
  [AddCommGroup A] [Module K A] {C : R → Type*} [∀ i, Fintype (C i)]

/-- Build the initial physical Gale word from values of one literal
conormal on the actual spanning third marks (not another tuple of forms). -/
theorem actual_gale_word_of_spanning_mark_values143 [DecidableEq R]
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (third : (R→K) →ₗ[K] A) (hthird : Function.Surjective third)
    (hΓ : third.comp Γ.transpose.mulVecLin=0) (f : A →ₗ[K] (V→K))
    (hLocal : ∀ i, f (third (Pi.single i 1)) ∈ LinearMap.range (pairFrame133 B i)) :
    ∃ word : Matrix ((i : R) × C i) Unit K, fixedPairGale B Γ*word=0 ∧
      (pairValues B word).mulVecLin=f.comp third ∧
      Support131 B word=LinearMap.range f := by
  classical
  choose w hw using hLocal
  let word : Matrix ((i : R) × C i) Unit K := Matrix.of fun ij _ => w ij.1 ij.2
  have hc (i : R) : (pairValues B word).col i=f (third (Pi.single i 1)) := by
    rw [← hw i]
    rfl
  have hMap : (pairValues B word).mulVecLin=f.comp third := by
    apply (Pi.basisFun K R).ext
    intro i
    rw [Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,
      LinearMap.comp_apply,hc]
  have hn : galeRelation Γ ≤ LinearMap.ker (f.comp third) := by
    apply LinearMap.range_le_ker_iff.mpr
    rw [LinearMap.comp_assoc,hΓ,LinearMap.comp_zero]
  let T := (galeRelation Γ).liftQ (f.comp third) hn
  have hT : T.comp (galeRelation Γ).mkQ=f.comp third := Submodule.liftQ_mkQ _ _ _
  have hk : fixedPairGale B Γ*word=0 := by
    apply (actual_conormal_iff B Γ word).mpr
    have hV (i : R) (v : V) : T (galeMark Γ i) v=pairValues B word v i := by
      have hh := congrFun (DFunLike.congr_fun hT (Pi.single i 1)) v
      exact hh.trans (congrFun (hc i).symm v)
    have hu (S : galeThird Γ→ₗ[K](V→K))
        (hS : ∀ i v, S (galeMark Γ i) v=pairValues B word v i) : S=T := by
      have hk : S.comp (galeRelation Γ).mkQ=T.comp (galeRelation Γ).mkQ := by
        apply (Pi.basisFun K R).ext
        intro i
        rw [Pi.basisFun_apply]
        ext v
        exact (hS i v).trans (hV i v).symm
      apply LinearMap.ext
      intro z
      funext v
      obtain ⟨a,rfl⟩ := (galeRelation Γ).mkQ_surjective z
      exact congrFun (DFunLike.congr_fun hk a) v
    exact ⟨T,hV,hu⟩
  refine ⟨word,hk,hMap,?_⟩
  change LinearMap.range (pairValues B word).mulVecLin=LinearMap.range f
  rw [hMap,LinearMap.range_comp,LinearMap.range_eq_top.mpr hthird,Submodule.map_top]


theorem actual_gale_relation_of_third_map143 [DecidableEq R]
    (third : (R→K) →ₗ[K] A) :
    ∃ Γ : Matrix (Fin (finrank K (LinearMap.ker third))) R K,
      galeRelation Γ = LinearMap.ker third ∧
      Γ.rank = finrank K (LinearMap.ker third) ∧ third.comp Γ.transpose.mulVecLin=0 := by
  classical
  let R₀ := LinearMap.ker third
  let b := Module.finBasis K R₀
  let L := R₀.subtype.comp b.equivFun.symm.toLinearMap
  let G := Matrix.toLin'.symm L
  let Γ := G.transpose
  have hG : Γ.transpose.mulVecLin=L := by
    simp [Γ,G,← Matrix.toLin'_apply']
  have hR : galeRelation Γ=R₀ := by
    change LinearMap.range Γ.transpose.mulVecLin=R₀
    rw [hG,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr b.equivFun.symm.surjective,Submodule.map_top,
      Submodule.range_subtype]
  refine ⟨Γ,hR,?_,?_⟩
  · rw [← Matrix.rank_transpose]
    change finrank K (galeRelation Γ) = _
    rw [hR]
  · exact LinearMap.range_le_ker_iff.mp (by change galeRelation Γ ≤ _; rw [hR])

#print axioms actual_gale_relation_of_third_map143
#print axioms actual_gale_word_of_spanning_mark_values143
end
end RectangularH3.Projective
