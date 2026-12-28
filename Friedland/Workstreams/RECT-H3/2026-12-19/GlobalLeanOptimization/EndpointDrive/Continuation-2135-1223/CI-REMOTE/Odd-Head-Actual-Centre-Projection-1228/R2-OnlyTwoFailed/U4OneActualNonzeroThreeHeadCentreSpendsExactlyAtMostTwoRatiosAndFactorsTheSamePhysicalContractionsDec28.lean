import TheActualTwoDimensionalQuotientByTheOneTrueProjectionCentreHasAllOfTheSameChosenNonzeroDistinctDirectionsNotMerelyDifferentCoordinateArraysDec27
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
namespace RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
open Submodule IntermediateField
open scoped BigOperators Classical
noncomputable section

/-- The two actual original ratios are the exact coefficients of the
pivot-elimination chart on the real linear quotient. Selecting the
nonzero pivot adds no field parameter. -/
def centreRatios {E:Type}[Field E](x:P3 E)(p:Fin 3):Fin 2→E:=
 fun i=>x (p.succAbove i)/x p

def actualCentreChart {E:Type}[Field E](x:P3 E)(p:Fin 3):P3 E→ₗ[E] (Fin 2→E) where
 toFun v:=fun i=>v (p.succAbove i)-centreRatios x p i*v p
 map_add' u v:=by
   funext i
   change u (p.succAbove i)+v (p.succAbove i)-centreRatios x p i*(u p+v p)=
     (u (p.succAbove i)-centreRatios x p i*u p)+(v (p.succAbove i)-centreRatios x p i*v p)
   ring
 map_smul' a v:=by
   funext i
   change a*v (p.succAbove i)-centreRatios x p i*(a*v p)=a*(v (p.succAbove i)-centreRatios x p i*v p)
   ring

theorem actual_nonzero_pivot_chart_kills_exactly_its_original_centre_line_dec28
 {E:Type}[Field E](x:P3 E)(p:Fin 3)(pn:x p≠0):
 LinearMap.ker (actualCentreChart x p)=centreLine x := by
 have zero:actualCentreChart x p x=0:=by
   funext i
   change x (p.succAbove i)-x (p.succAbove i)/x p*x p=0
   rw[div_mul_cancel₀ _ pn,sub_self]
 apply le_antisymm
 · intro v hv
   change actualCentreChart x p v=0 at hv
   apply Submodule.mem_span_singleton.mpr
   refine ⟨v p/x p,?_⟩
   funext j
   change v p/x p*x j=v j
   by_cases eq:j=p
   · subst j;exact div_mul_cancel₀ _ pn
   · obtain ⟨i,hi⟩:=Fin.exists_succAbove_eq eq
     have e:=congrFun hv i
     change v (p.succAbove i)-x (p.succAbove i)/x p*v p=0 at e
     rw[hi] at e
     have e':v j=x j/x p*v p:=sub_eq_zero.mp e
     rw[e'];ring
 · apply Submodule.span_le.mpr
   intro v hv
   have e:v=x:=Set.mem_singleton_iff.mp hv
   subst v;exact LinearMap.mem_ker.mpr zero

/-- The chart on the genuine quotient, not a coordinate substitute for its
selected projective marks. Its actual lift is injective. -/
def actualChartOnOriginalQuotient {E:Type}[Field E](x:P3 E)(p:Fin 3)(pn:x p≠0):
 ((P3 E) ⧸ centreLine x)→ₗ[E](Fin 2→E):=
 (centreLine x).liftQ (actualCentreChart x p) (actual_nonzero_pivot_chart_kills_exactly_its_original_centre_line_dec28 x p pn).ge

theorem the_actual_two_ratio_chart_preserves_all_selected_nonzero_distinct_original_quotient_directions_dec28
 {E I:Type}[Field E](x:P3 E)(p:Fin 3)(pn:x p≠0)(v:I→P3 E)
 (nz:∀i,(centreLine x).mkQ (v i)≠0)
 (sep:Function.Injective (fun i=>actualQuotientDirection x (v i))):
 (∀i,actualCentreChart x p (v i)≠0) ∧
 Function.Injective (fun i=>Submodule.span E {actualCentreChart x p (v i)}) := by
 let L:=actualChartOnOriginalQuotient x p pn
 have kl:LinearMap.ker L=⊥:=
   Submodule.ker_liftQ_eq_bot' (centreLine x) _ (actual_nonzero_pivot_chart_kills_exactly_its_original_centre_line_dec28 x p pn).symm
 have inj:=LinearMap.ker_eq_bot.mp kl
 have eq(i:I):L ((centreLine x).mkQ (v i))=actualCentreChart x p (v i):=rfl
 have labels(i:I):(actualQuotientDirection x (v i)).map L=Submodule.span E {actualCentreChart x p (v i)}:=by
   unfold actualQuotientDirection
   rw[Submodule.map_span,Set.image_singleton,eq]
 constructor
 · intro i h
   apply nz i
   apply inj
   rw[eq,h,map_zero]
 · intro i j h
   apply sep
   apply LinearMap.map_injective kl
   rw[labels,labels];exact h

/-- Exactly the two projective centre coordinates may be added to the
old physical field. All actual selected projected directions belong to
that enlarged field, even when the centre itself is outside the old
field. The unnormalized centre is not an extra parameter. -/
theorem actual_two_ratio_chart_of_every_owned_direction_costs_at_most_two_coefficients_dec28
 {K E I:Type}[Field K][Field E][Algebra K E](O:Finset E)(x:P3 E)(p:Fin 3)
 (v:I→P3 E)(mem:∀i j,v i j∈IntermediateField.adjoin K (O:Set E)):
 ∃R:Finset E,R.card≤2 ∧
   (∀j,centreRatios x p j∈IntermediateField.adjoin K ((O∪R:Finset E):Set E))∧
   ∀i j,actualCentreChart x p (v i) j∈IntermediateField.adjoin K ((O∪R:Finset E):Set E) := by
 classical
 let R:Finset E:=Finset.univ.image (centreRatios x p)
 let T:=IntermediateField.adjoin K ((O∪R:Finset E):Set E)
 have card:R.card≤2:=by
   simpa only[R,Finset.card_univ,Fintype.card_fin] using (Finset.card_image_le (s:=(Finset.univ:Finset (Fin 2))) (f:=centreRatios x p))
 have ratios (j:Fin 2):centreRatios x p j∈T:=
   IntermediateField.subset_adjoin K _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
 have mon:IntermediateField.adjoin K (O:Set E)≤T:=IntermediateField.adjoin.mono _ _ _ (fun _ h=>Finset.mem_union_left _ h)
 refine ⟨R,card,ratios,?_⟩
 intro i j
 exact T.sub_mem (mon (mem i (p.succAbove j))) (T.mul_mem (ratios j) (mon (mem i p)))

/-- Every original linear form with the actual centre in its kernel is
exactly its two uneliminated original components on the same ratio chart.
This applies in particular to contraction into all C×B coefficient
matrices, independently of their basis, rank or chosen point array. -/
theorem original_physical_contractions_killing_the_one_actual_centre_factor_through_its_two_ratio_chart_dec28
 {E M:Type}[Field E][AddCommGroup M][Module E M]
 (x:P3 E)(p:Fin 3)(pn:x p≠0)(f:P3 E→ₗ[E] M)(kill:f x=0)(v:P3 E):
 f v=∑ i:Fin 2,actualCentreChart x p v i • f (Pi.single (p.succAbove i) (1:E)) := by
 classical
 let a:=v p/x p
 have decomp:v=a • x+∑ i:Fin 2,actualCentreChart x p v i • Pi.single (p.succAbove i) (1:E):=by
   funext j
   simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
   change v j=a*x j+∑ i:Fin 2,actualCentreChart x p v i * ((Pi.single (p.succAbove i) (1:E) : P3 E) j)
   by_cases eq:j=p
   · subst j
     have ss:(∑ i:Fin 2,actualCentreChart x p v i * ((Pi.single (p.succAbove i) (1:E) : P3 E) p))=0:=by
       apply Finset.sum_eq_zero
       intro i _
       rw[Pi.single_eq_of_ne (Fin.ne_succAbove p i),mul_zero]
     rw[ss,add_zero];exact (div_mul_cancel₀ _ pn).symm
   · obtain ⟨i,hi⟩:=Fin.exists_succAbove_eq eq
     have ss:(∑ k:Fin 2,actualCentreChart x p v k * ((Pi.single (p.succAbove k) (1:E) : P3 E) j))=actualCentreChart x p v i:=by
       rw[Finset.sum_eq_single i]
       · rw[hi,Pi.single_eq_same,mul_one]
       · intro b _ ne
         have e:j≠p.succAbove b:=by
           intro eb
           exact ne ((Fin.succAbove_right_injective (p:=p)) (eb.symm.trans hi.symm))
         rw[Pi.single_eq_of_ne e,mul_zero]
       · simp
     rw[ss]
     change v j=v p/x p*x j+(v (p.succAbove i)-x (p.succAbove i)/x p*v p)
     rw[hi];ring
 calc f v=f (a • x+∑ i:Fin 2,actualCentreChart x p v i • Pi.single (p.succAbove i) (1:E)):=congrArg f decomp
      _=∑ i:Fin 2,actualCentreChart x p v i • f (Pi.single (p.succAbove i) (1:E)):=by
        rw[map_add,map_smul,kill,smul_zero,zero_add,map_sum]
        simp only[map_smul]
end
end RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
