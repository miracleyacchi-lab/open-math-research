import U4OneActualNonzeroThreeHeadCentreSpendsExactlyAtMostTwoRatiosAndFactorsTheSamePhysicalContractionsDec28
namespace RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
open Submodule IntermediateField
open scoped BigOperators Classical
noncomputable section

/-- A single actual base-field choice avoids every one of the finitely
many forbidden first-coordinate directions in a finite projected head.
Unlike adding a direction chosen in E, this spends no new generator. -/
theorem every_finite_family_of_actual_nonzero_two_directions_has_one_common_linear_base_field_coordinate_dec28
 {K E I:Type}[Field K][Field E][Algebra K E][Infinite K][Fintype I]
 (v:I→Fin 2→E)(nz:∀i,v i≠0):
 ∃l:K,∀i,v i 0+algebraMap K E l*v i 1≠0 := by
 classical
 let forbidden(i:I):K:=if h:∃ l:K,v i 0+algebraMap K E l*v i 1=0 then Classical.choose h else 0
 have unique(i:I)(l l':K)(hl:v i 0+algebraMap K E l*v i 1=0)(hl':v i 0+algebraMap K E l'*v i 1=0):l=l':=by
   have n:v i 1≠0:=by
     intro z
     have z0:v i 0=0:=by simpa only[z,mul_zero,add_zero] using hl
     apply nz i
     funext j;fin_cases j <;> first | exact z0 | exact z
   apply (algebraMap K E).injective
   have eq:(algebraMap K E l-algebraMap K E l')*v i 1=0:=by
     calc _=(v i 0+algebraMap K E l*v i 1)-(v i 0+algebraMap K E l'*v i 1):=by ring
          _=0:=by rw[hl,hl',sub_zero]
   exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right n)
 obtain ⟨l,hl⟩:=Infinite.exists_notMem_finset (Finset.univ.image forbidden)
 refine ⟨l,?_⟩
 intro i zero
 have e:∃l:K,v i 0+algebraMap K E l*v i 1=0:=⟨l,zero⟩
 have f:v i 0+algebraMap K E (forbidden i)*v i 1=0:=by
   dsimp[forbidden];rw[dif_pos e];exact Classical.choose_spec e
 apply hl
 exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,unique i _ _ f zero⟩

def actualSlope {E:Type}[Field E](l:E)(v:Fin 2→E):E:=v 1/(v 0+l*v 1)

/-- With the common first coordinate nonzero, the normalized slopes are
injective on the same previously distinct true quotient directions. -/
set_option maxHeartbeats 800000 in
theorem the_same_distinct_original_two_direction_lines_give_injective_slopes_in_the_common_base_field_chart_dec28
 {E I:Type}[Field E](l:E)(v:I→Fin 2→E)
 (nz:∀i,v i 0+l*v i 1≠0)(sep:Function.Injective (fun i=>Submodule.span E {v i})):
 Function.Injective (fun i=>actualSlope l (v i)) := by
 intro i j e
 change actualSlope l (v i) = actualSlope l (v j) at e
 let u(a:I):E:=v a 0+l*v a 1
 have n(a:I):u a≠0:=nz a
 have ratio(a:I):(u a)⁻¹ • v a=(fun p:Fin 2=>if p=0 then 1-l*actualSlope l (v a) else actualSlope l (v a)):=by
   funext p
   fin_cases p
   · change (v a 0+l*v a 1)⁻¹*v a 0=(if (0:Fin 2)=0 then 1-l*(v a 1/(v a 0+l*v a 1)) else v a 1/(v a 0+l*v a 1))
     rw[if_pos rfl]
     field_simp [nz a]
     ring
   · change (v a 0+l*v a 1)⁻¹*v a 1=(if (1:Fin 2)=0 then 1-l*(v a 1/(v a 0+l*v a 1)) else v a 1/(v a 0+l*v a 1))
     rw[if_neg (by decide),div_eq_mul_inv,mul_comm]
 have eq:(u i)⁻¹ • v i=(u j)⁻¹ • v j:=by rw[ratio i,ratio j,e]
 apply sep
 calc Submodule.span E {v i}=Submodule.span E {(u i)⁻¹ • v i}:=(Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (n i))) _).symm
      _=Submodule.span E {(u j)⁻¹ • v j}:=by rw[eq]
      _=Submodule.span E {v j}:=Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (n j))) _

/-- The true slopes belong to the same owner/centre field; choosing the
common nonvanishing coordinate over K adds no algebraic parameter. -/
theorem all_original_slope_values_of_the_common_two_direction_chart_belong_to_the_same_already_owned_field_dec28
 {K E I:Type}[Field K][Field E][Algebra K E](T:IntermediateField K E)
 (l:K)(v:I→Fin 2→E)(mem:∀i j,v i j∈T):
 ∀i,actualSlope (algebraMap K E l) (v i)∈T := by
 intro i
 exact T.div_mem (mem i 1) (T.add_mem (mem i 0) (T.mul_mem (T.algebraMap_mem l) (mem i 1)))

/-- Coordinates of the same two-dimensional contraction after the common
shear and first-coordinate normalization. No kernel hypothesis or new
contraction direction is assumed here. -/
theorem actual_normalized_slope_rewrites_the_same_original_two_direction_contraction_dec28
 {E M:Type}[Field E][AddCommGroup M][Module E M](l:E)(v:Fin 2→E)
 (a b:M)(nz:v 0+l*v 1≠0):
 v 0 • a+v 1 • b=(v 0+l*v 1) • (a+actualSlope l v • (b-l • a)) := by
 have h:(v 0+l*v 1)*actualSlope l v=v 1:=by
   unfold actualSlope
   rw[mul_comm,div_mul_cancel₀ _ nz]
 rw[smul_add,smul_smul,h,smul_sub,smul_smul,add_smul]
 have e:v 1*l=l*v 1:=mul_comm _ _
 rw[e]
 abel
end
end RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
