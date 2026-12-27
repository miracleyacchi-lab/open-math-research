import TheActualUnrestrictedOriginalGaleBankAtEachSeparateSourceColumnIsTheWeightedTruePhysicalInclusionIntoTheSameGlobalMarkedAnnihilatorDec26R4
import AllCommonMarkedDoublePolarBanksOverEveryGroundFieldRetainTheExactOrdinaryBudgetAfterTakingBothTrueAxisQuotientsDec26R2
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module LinearMap
open scoped BigOperators
noncomputable section
theorem n4_one_true_four_column_relation_and_all_preceding_ordinary_owners_charge_the_same_prefix_dec27
 {K:Type*}[Field K]{a b r k n q l:ℕ}
 (e:Fin n↪Fin r)(G:Fin k→Fin n→K)(x:Fin r→Fin a→K)(y:Fin r→Fin b→K)
 (raw:RawFieldDirect2135 e G x y)(hq:q≤k)
 (A:Fin l↪Fin n)(S:Fin 4↪Fin n)(dis:∀i j,A i≠S j)
 (zero:∀z:Fin k,q≤z.val→∀i,G z (A i)=0)
 (w:Fin 4→K)(nz:w≠0)(rel:∀z:Fin k,q≤z.val→∑j,w j*G z (S j)=0):
 (∑i,finrank K (both x y (e (A i))))+finrank K (↥(⨅j:Fin 4,both x y (e (S j)) : Submodule K (Bank K a b)))≤q*finrank K (full x y):=by
 classical
 let P:=fun i:Fin n=>both x y (e i)
 let C:Submodule K (Bank K a b):=⨅j:Fin 4,P (S j)
 let V:=∀i:Fin l,P (A i)
 let B:=∀z:Fin n,P z
 let insert:=fun i:Fin n=>LinearMap.single K (fun j=>(P j : Type _)) i
 let minor:=fun j:Fin 4=>Submodule.inclusion (iInf_le (fun j:Fin 4=>P (S j)) j)
 let Lf:V→ₗ[K]B:=∑i,(insert (A i)).comp (LinearMap.proj i)
 let Rt:C→ₗ[K]B:=∑j,w j • (insert (S j)).comp (minor j)
 let fill:(V×C)→ₗ[K]B:=Lf.comp (LinearMap.fst K V C)+Rt.comp (LinearMap.snd K V C)
 have Lread(v:V)(i:Fin l):Lf v (A i)=v i:=by
   dsimp only[Lf];rw[LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single i]
   · simp [insert];rfl
   · intro j _ ne
     simp [insert,Pi.single_eq_of_ne (fun h=>ne (A.injective h.symm))]
   · simp
 have Lzero(v:V)(j:Fin 4):Lf v (S j)=0:=by
   dsimp only[Lf];rw[LinearMap.sum_apply,Finset.sum_apply]
   apply Finset.sum_eq_zero;intro i _
   simp [insert,Pi.single_eq_of_ne (Ne.symm (dis i j))]
 have Rzero(v:C)(i:Fin l):Rt v (A i)=0:=by
   dsimp only[Rt];rw[LinearMap.sum_apply,Finset.sum_apply]
   apply Finset.sum_eq_zero;intro j _
   simp [insert,Pi.single_eq_of_ne (dis i j)]
 have Rread(v:C)(j:Fin 4):Rt v (S j)=w j • minor j v:=by
   dsimp only[Rt];rw[LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single j]
   · simp [insert]
   · intro i _ ne
     simp [insert,Pi.single_eq_of_ne (fun h=>ne (S.injective h.symm))]
   · simp
 have fillinj:Function.Injective fill:=by
   apply (LinearMap.ker_eq_bot).mp;apply LinearMap.ker_eq_bot'.mpr
   rintro ⟨v,t⟩ h
   have vzero:v=0:=by
     funext i
     have a0:=congrFun h (A i)
     change Lf v (A i)+Rt t (A i)=0 at a0
     rwa[Lread,Rzero,add_zero] at a0
   have wn:∃j,w j≠0:=by by_contra! no;exact nz (funext no)
   obtain ⟨j,wn⟩:=wn
   have a0:=congrFun h (S j)
   change Lf v (S j)+Rt t (S j)=0 at a0
   rw[Lzero,Rread,zero_add] at a0
   have tz:minor j t=0:=(smul_eq_zero.mp a0).resolve_left wn
   have clean:t=0:=Subtype.ext (congrArg (fun s:P (S j)=>s.val) tz)
   exact Prod.ext vzero clean
 let row:=fun z:Fin k=>trueOriginalPhysicalGaleRowAtEachFixedIndex e x y (G z)
 let inc:C→ₗ[K]full x y:=Submodule.inclusion (le_trans (iInf_le (fun j:Fin 4=>P (S j)) (0:Fin 4)) inf_le_left)
 have broken(z:Fin k)(late:q≤z.val)(v:V)(t:C):row z (fill (v,t))=0:=by
   change row z (Lf v+Rt t)=0
   rw[map_add]
   have lo:row z (Lf v)=0:=by
     dsimp only[Lf];rw[LinearMap.sum_apply,map_sum];apply Finset.sum_eq_zero;intro i _
     change row z (insert (A i) (v i))=0
     rw[show row z (insert (A i) (v i))=G z (A i) • _ from one_true_original_Gale_row_reads_each_isolated_native_input_through_its_own_authentic_weight_Dec26 ..,zero z late i,zero_smul]
   have hi:row z (Rt t)=(∑j,w j*G z (S j)) • inc t:=by
     dsimp only[Rt];rw[LinearMap.sum_apply,map_sum,Finset.sum_smul]
     apply Finset.sum_congr rfl;intro j _
     change row z (w j • (insert (S j) (minor j t)))=_
     rw[map_smul,show row z (insert (S j) (minor j t))=G z (S j) • _ from one_true_original_Gale_row_reads_each_isolated_native_input_through_its_own_authentic_weight_Dec26 ..,smul_smul]
     rfl
   rw[lo,hi,rel z late,zero_smul,zero_add]
 let initial:(V×C)→ₗ[K](Fin q→full x y):=LinearMap.pi fun z=> (row ⟨z.val,lt_of_lt_of_le z.isLt hq⟩).comp fill
 have direct:Function.Injective initial:=by
   apply (LinearMap.ker_eq_bot).mp;apply LinearMap.ker_eq_bot'.mpr
   rintro ⟨v,t⟩ h
   apply fillinj
   apply raw_independence_at_the_same_actual_marked_fin_family_makes_the_individual_original_row_reads_jointly_injective_Dec26 e G x y raw
   rw[map_zero,map_zero];funext z
   change row z (fill (v,t))=0
   by_cases small:z.val<q
   · exact congrFun h ⟨z.val,small⟩
   · exact broken z (by omega) v t
 have ans:=LinearMap.finrank_le_finrank_of_injective direct
 have pd:finrank K (V×C)=finrank K V+finrank K C:=Module.finrank_prod
 have vd:finrank K V=∑i:Fin l,finrank K (P (A i)):=Module.finrank_pi_fintype K
 have qd:finrank K (Fin q→full x y)=q*finrank K (full x y):=by rw[Module.finrank_pi_fintype];simp
 rw[pd,vd,qd] at ans;exact ans
#print axioms n4_one_true_four_column_relation_and_all_preceding_ordinary_owners_charge_the_same_prefix_dec27
end
end RectangularH3.Backwards107.YearEnd
