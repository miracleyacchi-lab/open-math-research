import U4V24ActualGroupLiteralOldRowsAndGoodRowsCountExactlyForEveryNativeMarkDec27
import U4TrueGroupRowLossPaysTheEntireLostStageUsingOnlyRealRelationCoefficientsAndNativeRankDec27
namespace RectangularH3.PaperPencil.V24GroupRowsDec27
open Matrix Submodule IntermediateField
open scoped BigOperators Classical
noncomputable section

/-- Actual contraction by one first direction. -/
def contraction {E:Type}[Field E]{e B C:ℕ}
 (F : Fin e→Matrix (Fin C) (Fin B) E)(ξ:Fin e→E):Matrix (Fin C) (Fin B) E :=
 fun i j=>∑ t:Fin e,ξ t*F t i j

theorem contracted_row_dec27 {E:Type}[Field E]{e B C:ℕ}
 (F : Fin e→Matrix (Fin C) (Fin B) E)(ξ:Fin e→E)(v:Fin B→E)(i:Fin C):
 (contraction F ξ).mulVec v i=∑ t:Fin e,ξ t*(F t).mulVec v i:=by
  change (∑ j:Fin B,(∑ t:Fin e,ξ t*F t i j)*v j)=_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro t _
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

/-- The rows of the native external group: own diagonal uses all e
directions, off-diagonal uses one fixed nonzero coordinate ξ=e₀. -/
def rowVector {E:Type}[Field E]{e B C g:ℕ}(he:0<e)
    (F : Fin e→Matrix (Fin C) (Fin B) E)(Y:Fin g→Fin B→E)
    (i j:Fin g)(h:Fin (rows e i j)):Fin C→E :=
 if eq:i=j then
   (F ⟨h.val,by have z:=h.isLt;rw [eq,own_rows_dec27 he] at z;exact z⟩).mulVec (Y j)
 else (F ⟨0,he⟩).mulVec (Y j)

def priorVector {E:Type}[Field E]{e B C g:ℕ}(he:0<e)
 (F:Fin e→Matrix (Fin C) (Fin B) E)(Y:Fin g→Fin B→E)(i j:Fin g)
 (h:PriorLabels e i j):Fin C→E := rowVector he F Y i h.1.1 h.2

def priorSpan {E:Type}[Field E]{e B C g:ℕ}(he:0<e)
 (F:Fin e→Matrix (Fin C) (Fin B) E)(Y:Fin g→Fin B→E)(i j:Fin g):
 Submodule E (Fin C→E) := Submodule.span E (Set.range (priorVector he F Y i j))

def Good {E:Type}[Field E]{e B C g:ℕ}(he:0<e)
 (F:Fin e→Matrix (Fin C) (Fin B) E)(Y:Fin g→Fin B→E)(j:Fin g):Prop :=
 ∀ i:Fin g,∀ u:Fin (rows e i j)→E,
   (∑ t,u t • rowVector he F Y i j t)∈priorSpan he F Y i j →
    ∀ t,u t=0

theorem actual_prior_row_entries_over_the_known_original_coefficient_and_earlier_mark_field_dec27
 {K E:Type}[Field K][Field E][Algebra K E]{e B C g:ℕ}(he:0<e)
 (P:Finset E)(F:Fin e→Matrix (Fin C) (Fin B) E)(Y:Fin g→Fin B→E)
 (i j:Fin g)(hF:∀ t u v,F t u v∈IntermediateField.adjoin K (P:Set E))
 (old:∀ t:Fin g,t<j→∀ u,Y t u∈IntermediateField.adjoin K (P:Set E)):
 ∀ h:PriorLabels e i j,∀ u,priorVector he F Y i j h u∈IntermediateField.adjoin K (P:Set E) := by
  intro h u
  unfold priorVector rowVector
  split <;> apply (IntermediateField.adjoin K (P:Set E)).sum_mem <;>
    intro v _ <;> exact (IntermediateField.adjoin K (P:Set E)).mul_mem (hF _ _ _) (old h.1.1 h.1.2 v)

/-- Each actual BAD stage consumes a real original prior-row relation,
not a supplied rank failure certificate. The stronger rank ≥2G+3
allows paying the ENTIRE g+e−1 planned rows via this single bad stage.
Every other native point/degree may remain arbitrary. -/
theorem actual_bad_original_group_stage_saves_all_its_planned_native_rows_dec27
 {K E:Type}[Field K][Field E][Algebra K E]{e B C g G p:ℕ}
 (he:0<e)(e3:e≤3)(gg:g≤G)(pstrong:2*G+3≤p)
 (P:Finset E)(F:Fin e→Matrix (Fin C) (Fin B) E)(Y:Fin g→Fin B→E)
 (j:Fin g)(bad:¬Good he F Y j)
 (hF:∀ t u v,F t u v∈IntermediateField.adjoin K (P:Set E))
 (old:∀ t:Fin g,t<j→∀ u,Y t u∈IntermediateField.adjoin K (P:Set E))
 (minrank:∀ ξ:Fin e→E,ξ≠0→p≤(contraction F ξ).rank):
 ∃ Q:Finset E,Q.card≤B-(g+e-1) ∧
   ∀ u,Y j u∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E) := by
  classical
  obtain ⟨i,c,rel,t0,nt⟩:
      ∃ (i:Fin g)(c:Fin (rows e i j)→E),
      (∑ t,c t • rowVector he F Y i j t)∈priorSpan he F Y i j ∧
      ∃ t,c t≠0 := by
    by_contra! h
    exact bad h
  obtain ⟨μ,hμ⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp rel
  let m:=Fintype.card (PriorLabels e i j)
  let ix:Fin m≃PriorLabels e i j := (Fintype.equivFin _).symm
  let prev (a:Fin m):Fin C→E:=priorVector he F Y i j (ix a)
  let coeff (a:Fin m):E:=μ (ix a)
  have pmem (a:Fin m)(u:Fin C):prev a u∈IntermediateField.adjoin K (P:Set E):=
    actual_prior_row_entries_over_the_known_original_coefficient_and_earlier_mark_field_dec27 he P F Y i j hF old (ix a) u
  have coord (u:Fin C):
      (∑ t:Fin (rows e i j),c t*(rowVector he F Y i j t u))=
       ∑ a:Fin m,coeff a*prev a u:=by
    have h:=congrFun hμ u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [← Equiv.sum_comp ix (fun h:PriorLabels e i j=>μ h*priorVector he F Y i j h u)] at h
    exact h.symm
  have jlt:j.val<g:=j.isLt
  by_cases own:i=j
  · subst i
    let ei:Fin e≃Fin (rows e j j):=finCongr (own_rows_dec27 he j).symm
    let ξ0 (t:Fin e):E:=c (ei t)
    obtain ⟨a0,ha0⟩:=ei.surjective t0
    let α:=ξ0 a0
    have αne:α≠0:=by change c (ei a0)≠0;rw [ha0];exact nt
    let ξ(t:Fin e):E:=ξ0 t/α
    have norm:ξ a0=1:=div_self αne
    have nonzero:ξ≠0:=by intro h;rw [h] at norm;exact zero_ne_one norm
    let coeff' (a:Fin m):E:=coeff a/α
    have ownerCoord (u:Fin C):
        (∑ t:Fin e,ξ0 t*(F t).mulVec (Y j) u)=∑ a:Fin m,coeff a*prev a u:=by
      have h:=coord u
      rw [← Equiv.sum_comp ei (fun t:Fin (rows e j j)=>c t*rowVector he F Y j j t u)] at h
      simpa [ξ0,rowVector,ei,finCongr] using h
    have actual:(contraction F ξ).mulVec (Y j)=fun u=>∑ a:Fin m,coeff' a*prev a u:=by
      funext u
      rw [contracted_row_dec27]
      simp only [ξ,coeff',div_mul_eq_mul_div,←Finset.sum_div,ownerCoord]
    have num:m=j.val:=previous_stage_owner_card_exact_dec27 j
    have budget:(e-1)+m+(g+e-1)≤p:=by omega
    exact RectangularH3.PaperPencil.v24_normalized_actual_diagonal_contraction_and_one_original_prior_row_relation_pay_a_whole_bad_stage_dec27
      (cost:=g+e-1) P F prev (Y j) coeff' ξ a0 norm hF pmem actual (minrank ξ nonzero) budget
  · let ei:Fin 1≃Fin (rows e i j):=finCongr (foreign_rows_dec27 i j own).symm
    let α:=c (ei 0)
    have tz:ei 0=t0:=by
      obtain ⟨l,hl⟩:=ei.surjective t0
      have all:l=0:=Subsingleton.elim _ _
      rw [all] at hl;exact hl
    have αne:α≠0:=by change c(ei 0)≠0;rw [tz];exact nt
    let coeff' (a:Fin m):E:=coeff a/α
    let ξ:Fin e→E:=Pi.single ⟨0,he⟩ 1
    have nonzero:ξ≠0:=by
      intro h
      have hh:=congrFun h (⟨0,he⟩:Fin e)
      simp [ξ] at hh
    have conEq:contraction F ξ=F ⟨0,he⟩:=by
      ext u v
      simp [contraction,ξ,Pi.single_apply,ite_mul]
    have rc:p≤(F ⟨0,he⟩).rank:=by simpa only [conEq] using minrank ξ nonzero
    have actual:(F ⟨0,he⟩).mulVec (Y j)=fun u=>∑ a:Fin m,coeff' a*prev a u:=by
      funext u
      have h:=coord u
      rw [← Equiv.sum_comp ei (fun t:Fin (rows e i j)=>c t*rowVector he F Y i j t u)] at h
      have rel':α*(F ⟨0,he⟩).mulVec (Y j) u=∑ a:Fin m,coeff a*prev a u:=by
        simpa [α,rowVector,own] using h
      have eq:=congrArg (fun x:E=>x/α) rel'
      have left:α*((F ⟨0,he⟩).mulVec (Y j) u)/α=(F ⟨0,he⟩).mulVec (Y j) u:=by
        rw [mul_comm]
        exact mul_div_cancel_right₀ _ αne
      simpa only [left,coeff',div_mul_eq_mul_div,←Finset.sum_div] using eq
    have count:m≤j.val+(e-1):=previous_stage_any_owner_card_upper_dec27 i j
    have budget:m+(g+e-1)≤p:=by omega
    exact RectangularH3.PaperPencil.v24_known_contraction_and_one_genuine_prior_row_relation_save_the_required_native_coordinates_dec27
      (cost:=g+e-1) P (F ⟨0,he⟩) prev (Y j) coeff' (hF _) pmem actual rc budget

#print axioms actual_bad_original_group_stage_saves_all_its_planned_native_rows_dec27
end
end RectangularH3.PaperPencil.V24GroupRowsDec27
