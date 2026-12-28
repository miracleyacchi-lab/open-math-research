import ActualFullWidthFreeGaleCutMatrixTopOnlyRangeIsTheSameAllOriginalOwnerPlanesAtExactlyTheUnchangedRawArrayDec28R2
import NativeReceiverConstraintGraphRankIncreaseIsExactlyTheUnroundedAddedPhysicalSpanMinusTheSameOriginalReceiverSumWithoutChoosingAnyOwnerBasisAtVariableMarksDec28

namespace RectangularH3.Gale.Actual6110
open Matrix MvPolynomial Module LinearMap Submodule
open scoped BigOperators Classical
noncomputable section

/-- The owner-coordinate row R_i=0 and its u anchor rows are independent
exactly as in the actual unrounded local cut. Every desired full bottom
target is hit by the literal old raw matrix; its top value remains whatever
that same physical input gives. -/
theorem nativeFreeActualFullRawGraphRangePlusTheExactTopOnlyRangeIsFullWhenTheOriginalLocalAnchorCutsAreOntoDec28
    {B u f E n:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (e:Fin n→Fin (B+1))(v:Fin (B+1)→ℂ)(raw:U2CutRaw1314 B u f→ℂ)
    (onto:∀i,Function.Surjective (nativeFreeActualAnchorRowsDec28 raw (e i))):
    let M:=(nativeFreeActualGraphDec28 (u:=u) (f:=f) e v).map (eval raw)
    let ins:=nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord
    M.mulVecLin.range⊔ins.range=⊤:=by
  classical
  intro M ins
  apply top_unique
  intro y _
  let g:Fin (B+1)→ℂ:=Pi.single 0 1
  let val:=fun l i j=>eval raw (u2RawCutVector1314 l i j)
  let base(i:Fin n):Fin (B+1)→ℂ:=Pi.single (e i) (y (.inl i))
  let right(i:Fin n)(l:Fin u):ℂ:=
    y (.inr (.inl (l,i)))-∑j,(g j+val (.inl l) (e i) j)*base i j
  choose t hit using fun i=>onto i (right i)
  let R:Fin n×Fin (B+1)→ℂ:=fun p=>(t p.1).val p.2 + base p.1 p.2
  obtain ⟨r0,r1,_,_,_⟩:=nativeFreeActualGraphAllFiveRowEvaluationsDec28 e v raw R
  have own(i:Fin n):M.mulVec R (.inl i)=y (.inl i):=by
    rw [r0]
    change (t i).val (e i)+base i (e i)=_
    rw [show (t i).val (e i)=0 from LinearMap.mem_ker.mp (t i).property]
    rw [zero_add]
    exact Pi.single_eq_same _ _
  have anc(l:Fin u)(i:Fin n):M.mulVec R (.inr (.inl (l,i)))=y (.inr (.inl (l,i))):=by
    rw [r1]
    change (∑j,(g j+val (.inl l) (e i) j)*((t i).val j+base i j))=_
    rw [show (∑j,(g j+val (.inl l) (e i) j)*((t i).val j+base i j))=
       (∑j,(g j+val (.inl l) (e i) j)*(t i).val j)+
       (∑j,(g j+val (.inl l) (e i) j)*base i j) by
        simp_rw [mul_add,Finset.sum_add_distrib]]
    have h:(∑j,(g j+val (.inl l) (e i) j)*(t i).val j)=right i l:=congrFun (hit i) l
    rw [h]
    exact sub_add_cancel _ _
  let T(q:U2CutRows1314 n 1 (B+1) u f):ℂ:=y q-M.mulVec R q
  let x:Fin E→ℂ:=fun j=>match ord j with
     | .inl k=>T (.inr (.inr (.inl (0,k))))
     | .inr (.inl k)=>T (.inr (.inr (.inr (.inl (0,k)))))
     | .inr (.inr l)=>T (.inr (.inr (.inr (.inr (0,l)))))
  have res:ins x=y-M.mulVec R:=by
    funext q
    rcases q with i|⟨l,i⟩|⟨p,j⟩|⟨p,j⟩|⟨p,l⟩
    · change (0:ℂ)=y (.inl i)-M.mulVec R (.inl i)
      rw [own,sub_self]
    · change (0:ℂ)=y (.inr (.inl (l,i)))-M.mulVec R (.inr (.inl (l,i)))
      rw [anc,sub_self]
    · have eq:p=0:=Subsingleton.elim _ _
      subst p
      change x (ord.symm (.inl j))=T (.inr (.inr (.inl (0,j))))
      unfold x
      rw [ord.apply_symm_apply]
    · have eq:p=0:=Subsingleton.elim _ _
      subst p
      change x (ord.symm (.inr (.inl j)))=T (.inr (.inr (.inr (.inl (0,j)))))
      unfold x
      rw [ord.apply_symm_apply]
    · have eq:p=0:=Subsingleton.elim _ _
      subst p
      change x (ord.symm (.inr (.inr l)))=T (.inr (.inr (.inr (.inr (0,l)))))
      unfold x
      rw [ord.apply_symm_apply]
  have h1:M.mulVec R∈M.mulVecLin.range⊔ins.range:=Submodule.mem_sup_left ⟨R,rfl⟩
  have h2:ins x∈M.mulVecLin.range⊔ins.range:=Submodule.mem_sup_right ⟨x,rfl⟩
  have h:ins x+M.mulVec R∈M.mulVecLin.range⊔ins.range:=(M.mulVecLin.range⊔ins.range).add_mem h2 h1
  rw [res,sub_add_cancel] at h
  exact h

/-- Exact physical rank identity: the actual original lower owner and
anchor bill n(u+1) plus the same genuine joint ambient polar sum.
This uses the one shared generic linear-algebra increment theorem,
rather than inspecting any independent moving basis of owner kernels. -/
theorem nativeFreeOriginalGraphRankExactlyBottomOwnerAnchorBillPlusTheSamePhysicalSumDec28
    {B u f E n:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (e:Fin n→Fin (B+1))(v:Fin (B+1)→ℂ)(raw:U2CutRaw1314 B u f→ℂ)
    (onto:∀i,Function.Surjective (nativeFreeActualAnchorRowsDec28 raw (e i))):
    let M:=(nativeFreeActualGraphDec28 (u:=u) (f:=f) e v).map (eval raw)
    let K:=fun i:Fin n=>nativeFreeActualCutPolarDec28 ord v raw (e i)
    M.rank=n*(u+1)+finrank ℂ (Finset.univ.sup K):=by
  classical
  intro M K
  let ins:=nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord
  have inj:Function.Injective ins:=nativeFreeTopOnlyIsInjectiveDec28 ord
  have join:M.mulVecLin.range⊔ins.range=⊤:=
    nativeFreeActualFullRawGraphRangePlusTheExactTopOnlyRangeIsFullWhenTheOriginalLocalAnchorCutsAreOntoDec28 ord e v raw onto
  have kEq:M.mulVecLin.range.comap ins=Finset.univ.sup K:=
    nativeFreeActualGraphTopOnlyRangeEqualsTheCompleteSelectedOriginalOwnerPolarSumDec28 ord e v raw
  have inc:=RectangularH3.Gale.FullOriginalSeparateRowsDec28.the_increase_of_the_original_constraint_matrix_column_rank_on_marked_sender_directions_is_its_actual_extra_span_modulo_the_true_receiver
    ins inj M.mulVecLin.range (⊤:Submodule ℂ (Fin E→ℂ))
  change finrank ℂ (M.mulVecLin.range⊔(⊤:Submodule ℂ (Fin E→ℂ)).map ins)+finrank ℂ (M.mulVecLin.range.comap ins)=
    finrank ℂ M.mulVecLin.range+finrank ℂ (M.mulVecLin.range.comap ins⊔⊤) at inc
  rw [Submodule.map_top,join,kEq,sup_top_eq] at inc
  have actualE:Fintype.card (Real6110Outputs1606 (B+1) f)=E:=by
    simpa only [Fintype.card_fin] using (Fintype.card_congr ord).symm
  have cardY:Fintype.card (U2CutRows1314 n 1 (B+1) u f)=n*(u+1)+E:=by
    change Fintype.card (Fin n⊕(Fin u×Fin n)⊕(Fin 1×Fin (B+1))⊕(Fin 1×Fin (B+1))⊕(Fin 1×Fin f))=_
    change Fintype.card (Fin (B+1)⊕(Fin (B+1)⊕Fin f))=E at actualE
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,one_mul] at actualE ⊢
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm n u]
    omega
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,cardY,finrank_top,Module.finrank_pi,Fintype.card_fin] at inc
  change finrank ℂ M.mulVecLin.range=_
  omega

end
end RectangularH3.Gale.Actual6110
