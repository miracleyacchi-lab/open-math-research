import U4OriginalAllGoodStageRowsAreIndependentlyPaidOverTheTrueEarlierRowSpanDec27
namespace RectangularH3.PaperPencil
open Submodule
open scoped BigOperators Classical
noncomputable section
theorem audit_v24_all_actual_rows_of_every_good_stage_are_jointly_linearly_independent_dec27
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {g:ℕ} (m : Fin g→ℕ) (rows : ∀ i:Fin g,Fin (m i)→V)
    (W : Fin g→Submodule K V)
    (prev : ∀ i j:Fin g, i<j → ∀ h:Fin (m i),rows i h∈W j)
    (good : Fin g→Prop)
    (ok : ∀ i:Fin g,good i → ∀ c:Fin (m i)→K,
      (∑ h,c h • rows i h)∈W i → ∀ h,c h=0) :
    LinearIndependent K (fun p : Σ i:{i:Fin g // good i},Fin (m i.1) => rows p.1.1 p.2) := v24_all_actual_rows_of_every_good_stage_are_jointly_linearly_independent_dec27 m rows W prev good ok
#print axioms audit_v24_all_actual_rows_of_every_good_stage_are_jointly_linearly_independent_dec27
end
end RectangularH3.PaperPencil
