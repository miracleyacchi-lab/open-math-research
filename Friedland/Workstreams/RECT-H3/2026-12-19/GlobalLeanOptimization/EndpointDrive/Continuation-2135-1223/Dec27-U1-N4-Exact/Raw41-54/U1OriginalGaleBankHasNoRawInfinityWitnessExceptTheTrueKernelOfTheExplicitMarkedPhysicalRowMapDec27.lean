import TheActualUnrestrictedOriginalGaleBankAtEachSeparateSourceColumnIsTheWeightedTruePhysicalInclusionIntoTheSameGlobalMarkedAnnihilatorDec26R4
import M2EffectiveFloorBudget2135
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module LinearMap
open scoped BigOperators
noncomputable section
/-- The actual (quantified) original §6.79 field request is *equivalent* to
the injectivity checked by the 41 backward panels, not only necessary for it. -/
theorem original_marked_raw_Gale_is_iff_joint_injectivity_on_the_original_polar_spaces_dec27
 {K:Type*}[Field K]{a b r n k:ℕ}
 (e:Fin n↪Fin r)(g:Fin k→Fin n→K)(x:Fin r→Fin a→K)(y:Fin r→Fin b→K) :
 RawFieldDirect2135 e g x y ↔
 Function.Injective (LinearMap.pi (fun z=>trueOriginalPhysicalGaleRowAtEachFixedIndex e x y (g z))) := by
 classical
 constructor
 · exact raw_independence_at_the_same_actual_marked_fin_family_makes_the_individual_original_row_reads_jointly_injective_Dec26 e g x y
 · intro hin B hm hr hl hg
   let v : ∀i,both x y (e i) := fun i=>⟨B i,by
     refine ⟨?_,?_,?_⟩
     · change allmarks x y (B i)=0
       funext z
       simpa only [allmarks, LinearMap.pi_apply,point_apply,Pi.zero_apply] using hm i z
     · change (LinearMap.pi (fun j=>leftAt (x (e i)) j)) (B i)=0
       funext j
       simpa only [LinearMap.pi_apply,left_apply,Pi.zero_apply] using hl i j
     · change (LinearMap.pi (fun h=>rightAt (y (e i)) h)) (B i)=0
       funext h
       simpa only [LinearMap.pi_apply,right_apply,Pi.zero_apply] using hr i h⟩
   let row:=fun z=>trueOriginalPhysicalGaleRowAtEachFixedIndex e x y (g z)
   let bank:=LinearMap.pi row
   have read (z:Fin k)(b':Fin b)(a':Fin a):
      (bank v z).val b' a'=∑i,g z i*(v i).val b' a':=by
     simp [bank,row,trueOriginalPhysicalGaleRowAtEachFixedIndex,Finset.sum_apply];rfl
   have hv:bank v=0 :=by
     funext z; apply Subtype.ext; funext b' a'
     change (bank v z).val b' a'=0
     rw[read]; exact hg z b' a'
   have hz : v = 0 := hin (hv.trans (map_zero bank).symm)
   intro i
   exact congrArg Subtype.val (congrFun hz i)
#check @original_marked_raw_Gale_is_iff_joint_injectivity_on_the_original_polar_spaces_dec27
#print axioms original_marked_raw_Gale_is_iff_joint_injectivity_on_the_original_polar_spaces_dec27
#print M2FloorSupport2135
#print effectiveFloorRawPeriodHit560185
end
end RectangularH3.Backwards107.YearEnd
