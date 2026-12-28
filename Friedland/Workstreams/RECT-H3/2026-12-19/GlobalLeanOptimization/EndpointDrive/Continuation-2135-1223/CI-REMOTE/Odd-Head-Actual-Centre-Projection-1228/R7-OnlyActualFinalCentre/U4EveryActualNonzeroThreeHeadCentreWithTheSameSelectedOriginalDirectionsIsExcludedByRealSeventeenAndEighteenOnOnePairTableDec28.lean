import U4TheActualNormalizedProjectedTwoPlanePencilHasTheSameOriginalThreePlanePhysicalContractionsAndAllOriginalPairEquationsDec28
import U4TheActualInjectiveTwoPlaneProjectionWithTheSameRealOutsideSingletonsIsImpossibleByOriginalEquationEighteenDec28
import U4AnyOriginalTwoDirectionKernelOnTheTrueUnchangedMarkedPairsIsImpossibleWheneverV24SeventeenPaysTheOutsideBudgetDec28
import U4ThirteenGenuineContractionRowsOnEveryOneOfThe1367Physical44By64PairsWithoutAnyRankSupplierDec28
namespace RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
open Matrix IntermediateField V24GroupRowsDec27
open RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
open RectangularH3.OriginalFirstKernelSquareDec28
open scoped BigOperators Classical
noncomputable section

/-- An owned arm on one physical C-axis coordinate is the original
unreindexed Y-arm row of the exact same physical matrix. -/
theorem actual_pair_with_one_original_C_coordinate_is_the_original_Y_arm_row_dec28
 {E B C:Type}[Field E][Fintype B][Fintype C][DecidableEq C]
 (A:Matrix C B E)(y:B→E)(j:C):actualPair A y (Pi.single j 1)=∑i:B,y i*A j i := by
 classical
 unfold actualPair
 apply Finset.sum_congr rfl
 intro i _
 rw[Finset.sum_eq_single j]
 · rw[Pi.single_eq_same,one_mul,mul_comm]
 · intro k _ ne;rw[Pi.single_eq_of_ne ne,zero_mul,zero_mul]
 · simp

theorem actual_pair_with_one_original_B_coordinate_is_the_original_Z_arm_row_dec28
 {E B C:Type}[Field E][Fintype B][Fintype C][DecidableEq B]
 (A:Matrix C B E)(z:C→E)(i:B):actualPair A (Pi.single i 1) z=∑j:C,z j*A j i := by
 classical
 unfold actualPair
 rw[Finset.sum_eq_single i]
 · simp only[Pi.single_eq_same,mul_one]
 · intro k _ ne;apply Finset.sum_eq_zero;intro j _;rw[Pi.single_eq_of_ne ne,mul_zero]
 · simp

/-- Every original marked pair appears exactly once in the selected
k' versus complete singleton complement table. Fin 1 group labels add
no coordinate and have no independent second instance. -/
def projectedOriginalSingletonLabelEquiv (B C k u:ℕ):
 V24LocalActualMarkLabelsDec27 B C k u (fun _=>1)≃((Fin k⊕Fin u)×(Fin B⊕Fin C)) where
 toFun:=fun p=>match p with
   | .inl (i,w)=>(.inl i,w)
   | .inr ⟨i,(_,w)⟩=>(.inr i,w)
 invFun:=fun p=>match p with
   | (.inl i,w)=>.inl (i,w)
   | (.inr i,w)=>.inr ⟨i,(0,w)⟩
 left_inv:=by
   intro p
   rcases p with ⟨i,w⟩|⟨i,j,w⟩
   · rfl
   · have e:j=(0:Fin 1):=Subsingleton.elim _ _
     subst j;rfl
 right_inv:=by rintro ⟨q,w⟩;cases q <;> rfl

/-- The original §6.129 actual chosen centre is impossible. The incoming
selection is the exact already verified actual projective quotient
selection from the fixed global head, with all remaining original points
preserved. (17) handles a second kernel using one true remaining matrix;
(18) handles an injective quotient after charging exactly two ratios.
All contractions, physical pair equations, and all algebraically
independent coordinates are retained on the identical original table. -/
theorem every_true_three_plane_centre_is_impossible_with_its_real_selected_kprime_and_complement_and_original_equations_seventeen_eighteen_dec28
 {E:Type}[Field E][Algebra ℂ E]{B C t r k u:ℕ}
 (hb:0<B)(hc:0<C)(kt:k≤B)(kc:k≤C)(total:k+u=r)(rankle:r≤B*C)
 (seventeen:(B+1-k)*(C+1-k)≤u)(eighteen:2*(B*C-r)+2≤k*(B+C-2))
 (rankroom:4*(B+C)<r)
 (marks:PaperPairOnly2135 B C r→E)(ind:AlgebraicIndependent ℂ marks)
 (head:Fin t↪Fin r)(base:Fin t→P3 ℂ)
 (F:Fin 3→Matrix (Fin C) (Fin B) E)(live:F≠0)
 (diag:∀i:Fin r,∀d:Fin 3,actualPair (F d) (fun b=>marks (.inl (i,b))) (fun c=>marks (.inr (i,c)))=0)
 (armsY:∀(p:Fin t)(w:Fin C→E),dot3 (fun d=>algebraMap ℂ E (base p d))
    (fun d=>actualPair (F d) (fun b=>marks (.inl (head p,b))) w)=0)
 (armsZ:∀(p:Fin t)(w:Fin B→E),dot3 (fun d=>algebraMap ℂ E (base p d))
    (fun d=>actualPair (F d) w (fun c=>marks (.inr (head p,c))))=0)
 (x:P3 E)(xne:x≠0)(kill:contraction F x=0)
 (pick:Fin k↪Fin t)(en:Fin k⊕Fin u≃Fin r)(ep:∀i,en (.inl i)=head (pick i))
 (survives:∀i,(centreLine x).mkQ (fun d=>algebraMap ℂ E (base (pick i) d))≠0)
 (distinct:Function.Injective (fun i=>actualQuotientDirection x (fun d=>algebraMap ℂ E (base (pick i) d)))):False := by
 classical
 obtain ⟨p,pn⟩:∃p:Fin 3,x p≠0:=by
   by_contra! none;exact xne (funext none)
 let v:Fin k→P3 E:=fun i d=>algebraMap ℂ E (base (pick i) d)
 let w:Fin k→Fin 2→E:=fun i=>actualCentreChart x p (v i)
 obtain ⟨wnz,wsep⟩:=the_actual_two_ratio_chart_preserves_all_selected_nonzero_distinct_original_quotient_directions_dec28 x p pn v survives distinct
 letI : Infinite ℂ := Infinite.of_injective (fun n:ℕ => (n:ℂ)) Nat.cast_injective
 obtain ⟨l,lnz⟩:=every_finite_family_of_actual_nonzero_two_directions_has_one_common_linear_base_field_coordinate_dec28 (K:=ℂ) w wnz
 let L:=algebraMap ℂ E l
 let s:Fin k→E:=fun i=>actualSlope L (w i)
 have sinj:Function.Injective s:=the_same_distinct_original_two_direction_lines_give_injective_slopes_in_the_common_base_field_chart_dec28 L w lnz wsep
 let G:=projectedOriginalPencil F p L
 have Glive:G≠0:=the_same_nonzero_three_plane_form_has_true_nonzero_projected_two_plane_slices_dec28 F x p pn kill L live
 let read:((Fin k⊕Fin u)×(Fin B⊕Fin C))≃PaperPairOnly2135 B C r:=
   (Equiv.prodCongr en (Equiv.refl _)).trans (Equiv.prodSumDistrib _ _ _)
 let read2:= (projectedOriginalSingletonLabelEquiv B C k u).trans read
 let table:V24LocalActualMarkLabelsDec27 B C k u (fun _=>1)→E:=marks∘read2
 have ind2:AlgebraicIndependent ℂ table:=ind.comp read2 read2.injective
 let O:Finset E:=Finset.univ.image (fun l:Fin k×(Fin B⊕Fin C)=>table (.inl l))
 have vmem(i:Fin k)(d:Fin 3):v i d∈IntermediateField.adjoin ℂ (O:Set E):=
   (IntermediateField.adjoin ℂ (O:Set E)).algebraMap_mem _
 obtain ⟨R,rcard,_,wm⟩:=actual_two_ratio_chart_of_every_owned_direction_costs_at_most_two_coefficients_dec28 O x p v vmem
 have sm:∀i,s i∈IntermediateField.adjoin ℂ ((O∪R:Finset E):Set E):=
   all_original_slope_values_of_the_common_two_direction_chart_belong_to_the_same_already_owned_field_dec28 _ l w wm
 have gdiag (i:Fin r)(d:Fin 2):actualPair (G d) (fun b=>marks (.inl (i,b))) (fun c=>marks (.inr (i,c)))=0:=
   all_same_original_pair_diagonals_survive_in_the_actual_projected_two_plane_pencil_dec28 F p L _ _ (diag i) d
 have gy(i:Fin k)(z:Fin C→E):
   actualPair (G 0) (fun b=>marks (read (.inl i,.inl b))) z+s i*actualPair (G 1) (fun b=>marks (read (.inl i,.inl b))) z=0:=by
   have e:=every_actual_selected_projected_owner_arm_is_the_same_original_three_plane_arm_at_its_true_normalized_slope_dec28 F x p pn kill L (v i) (lnz i)
     (fun b=>marks (.inl (head (pick i),b))) z (armsY (pick i) z)
   change actualPair (G 0) (fun b=>marks (.inl (en (.inl i),b))) z+s i*actualPair (G 1) (fun b=>marks (.inl (en (.inl i),b))) z=0
   rw[ep];exact e
 have gz(i:Fin k)(y:Fin B→E):
   actualPair (G 0) y (fun c=>marks (read (.inl i,.inr c)))+s i*actualPair (G 1) y (fun c=>marks (read (.inl i,.inr c)))=0:=by
   have e:=every_actual_selected_projected_owner_arm_is_the_same_original_three_plane_arm_at_its_true_normalized_slope_dec28 F x p pn kill L (v i) (lnz i)
     y (fun c=>marks (.inr (head (pick i),c))) (armsZ (pick i) y)
   change actualPair (G 0) y (fun c=>marks (.inr (en (.inl i),c)))+s i*actualPair (G 1) y (fun c=>marks (.inr (en (.inl i),c)))=0
   rw[ep];exact e
 by_cases noKernel:∀ξ:Fin 2→E,ξ≠0→contraction G ξ≠0
 · have actualDiag(i:Fin r)(d:Fin 2):
      (∑j:Fin C,(G d).mulVec (fun b=>marks (.inl (i,b))) j*marks (.inr (i,j)))=0:=by
     have e:=gdiag i d
     rw[actual_pair_is_the_original_dot_of_the_physical_matrix_vector_contraction] at e
     simpa only[dotProduct,mul_comm] using e
   have rank:=all_original_nonzero_contractions_on_one_table_have_true_rank_beyond_the_strict_coarse_budget
     (h:=4) hb hc rankroom marks ind G actualDiag noKernel
   have own:(∀i d,actualPair (G d) (fun b=>table (.inl (i,.inl b))) (fun c=>table (.inl (i,.inr c)))=0) ∧
      (∀(i:Fin k)(z:Fin C→E),actualPair (G 0) (fun b=>table (.inl (i,.inl b))) z+s i*actualPair (G 1) (fun b=>table (.inl (i,.inl b))) z=0)∧
      (∀(i:Fin k)(y:Fin B→E),actualPair (G 0) y (fun c=>table (.inl (i,.inr c)))+s i*actualPair (G 1) y (fun c=>table (.inl (i,.inr c)))=0):=by
     refine ⟨?_,gy,gz⟩
     intro i d;exact gdiag (en (.inl i)) d
   have outside(i:Fin u)(d:Fin 2):
      (∑j:Fin C,(G d).mulVec (fun b=>table (.inr ⟨i,(0,.inl b)⟩)) j*table (.inr ⟨i,(0,.inr j)⟩))=0:=
     actualDiag (en (.inr i)) d
   exact the_true_injective_projected_two_plane_and_its_same_owned_slopes_and_real_outside_singletons_contradict_original_eighteen_dec28
     table ind2 R rcard s sinj sm hb hc kt kc total rankle eighteen G Glive own outside rank
 · push_neg at noKernel
   obtain ⟨ξ,ξnz,ξkill⟩:=noKernel
   have coeff:ξ 0≠0∨ξ 1≠0:=by
     by_contra! bad;apply ξnz;funext d;fin_cases d <;> first | exact bad.1 | exact bad.2
   have capped(i:Fin k):Fintype.card {j:Fin k//s j=s i}≤1:=by
     haveI:Subsingleton {j:Fin k//s j=s i}:=⟨fun a b=>Subtype.ext (sinj (a.2.trans b.2.symm))⟩
     exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
   let H:Fin 2→Fin B→Fin C→E:=fun d i j=>G d j i
   have ker(i:Fin B)(j:Fin C):ξ 0*H 0 i j+ξ 1*H 1 i j=0:=by
     have hh:=congrFun (congrFun ξkill j) i
     simpa only[H,contraction,Fin.sum_univ_two] using hh
   have ya(i:Fin k)(j:Fin C):
      (∑b:Fin B,marks (read (.inl i,.inl b))*(H 0 b j+s i*H 1 b j))=0:=by
     have e:=gy i (Pi.single j 1)
     rw[actual_pair_with_one_original_C_coordinate_is_the_original_Y_arm_row_dec28,actual_pair_with_one_original_C_coordinate_is_the_original_Y_arm_row_dec28] at e
     simp only[H,mul_add,Finset.sum_add_distrib]
     rw[Finset.mul_sum,← Finset.sum_add_distrib] at e
     rw[← Finset.sum_add_distrib]
     convert e using 1
     apply Finset.sum_congr rfl;intro b _;ring
   have za(i:Fin k)(j:Fin B):
      (∑c:Fin C,marks (read (.inl i,.inr c))*(H 0 j c+s i*H 1 j c))=0:=by
     have e:=gz i (Pi.single j 1)
     rw[actual_pair_with_one_original_B_coordinate_is_the_original_Z_arm_row_dec28,actual_pair_with_one_original_B_coordinate_is_the_original_Z_arm_row_dec28] at e
     simp only[H,mul_add,Finset.sum_add_distrib]
     rw[Finset.mul_sum,← Finset.sum_add_distrib] at e
     rw[← Finset.sum_add_distrib]
     convert e using 1
     apply Finset.sum_congr rfl;intro c _;ring
   have out(i:Fin u)(d:Fin 2):
       (∑b:Fin B,∑c:Fin C,(marks (read (.inr i,.inl b))*marks (read (.inr i,.inr c)))*H d b c)=0:=by
     have e:=gdiag (en (.inr i)) d
     unfold actualPair at e
     convert e using 1
     apply Finset.sum_congr rfl;intro b _
     apply Finset.sum_congr rfl;intro c _
     change (marks (.inl (en (.inr i),b))*marks (.inr (en (.inr i),c)))*G d c b=marks (.inr (en (.inr i),c))*G d c b*marks (.inl (en (.inr i),b))
     ring
   have zero:=all_actual_nonzero_two_direction_candidates_with_a_first_kernel_are_excluded_on_the_original_marks_by_v24_seventeen
      (G:=1) marks ind read.toEmbedding s capped H (ξ 0) (ξ 1) coeff ker ya za out (by simpa only[Fintype.card_fin] using seventeen)
   apply Glive
   funext d j i
   exact congrFun (congrFun (congrFun zero d) i) j
end
end RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
