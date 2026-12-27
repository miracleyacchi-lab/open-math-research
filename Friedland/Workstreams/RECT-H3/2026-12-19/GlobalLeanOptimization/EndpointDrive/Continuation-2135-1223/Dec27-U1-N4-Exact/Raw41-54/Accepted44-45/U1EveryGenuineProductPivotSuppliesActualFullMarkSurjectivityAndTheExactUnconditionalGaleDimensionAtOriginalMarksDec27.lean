import U1TheOriginalAllMarkAndBothOwnerGaleEquationsAreExactlyTheFlattenedRowsAtTheSameTwoAxesDec27
namespace RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
open RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module Matrix LinearMap
open scoped BigOperators Matrix
noncomputable section
variable {K:Type*}[Field K]{a b r:ℕ}
def genuineOriginalSingleCell(i:Fin a)(j:Fin b) : Bank K a b :=
 fun v u=>if v=j then if u=i then 1 else 0 else 0
theorem actual_point_evaluates_an_original_single_cell_dec27
 (X:Fin a→K)(Y:Fin b→K)(i:Fin a)(j:Fin b):
 point X Y (genuineOriginalSingleCell i j)=Y j*X i:=by
 classical
 simp [point_apply,genuineOriginalSingleCell,mul_ite]
theorem a_true_surjective_original_product_minor_gives_the_global_annihilator_its_exact_native_dimension_without_a_raw_or_genericity_supplier_dec27
 (x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(u:Fin r→Fin r)(ur:Function.Surjective u)
 (I:Fin r→Fin a)(J:Fin r→Fin b)
 (surj:Function.Surjective (Matrix.mulVec (Matrix.of fun (t z:Fin r)=>x (u t) (I z)*y (u t) (J z)))):
 Function.Surjective (allmarks x y) ∧ finrank K (full x y)=a*b-r:=by
 classical
 have onto:Function.Surjective (allmarks x y):=by
  intro w
  obtain ⟨v,hv⟩:=surj (fun t=>w (u t))
  refine ⟨∑z,v z • genuineOriginalSingleCell (I z) (J z), ?_⟩
  funext j
  obtain ⟨i,rfl⟩:=ur j
  have h:=congrFun hv i
  change point (x (u i)) (y (u i)) _=_
  rw[map_sum]
  simp only [map_smul,smul_eq_mul,actual_point_evaluates_an_original_single_cell_dec27]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply] at h
  convert h using 1
  apply Finset.sum_congr rfl;intro z _;ring
 refine ⟨onto,?_⟩
 have rank:=(allmarks x y).finrank_range_add_finrank_ker
 change finrank K (range (allmarks x y)) + finrank K (full x y)=finrank K (Bank K a b) at rank
 rw[LinearMap.range_eq_top.mpr onto] at rank
 have base:finrank K (Bank K a b)=a*b:=by
  rw[show finrank K (Bank K a b)=∑_i:Fin b,finrank K (Fin a→K) from Module.finrank_pi_fintype K]
  simp[mul_comm]
 have dim:finrank K (⊤ : Submodule K (Fin r→K))=r:=by simp
 rw[dim,base] at rank;omega
#print axioms a_true_surjective_original_product_minor_gives_the_global_annihilator_its_exact_native_dimension_without_a_raw_or_genericity_supplier_dec27
end
end RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
