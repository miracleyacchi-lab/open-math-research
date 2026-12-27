import U2EveryTrueOwnerInTheSmallDefectGroupUsesOnePhysicalEigenbasisAndTheSameCompleteRowBankDec25
namespace RectangularH3.Gale
open Matrix MvPolynomial LinearMap Module
open scoped BigOperators
noncomputable section
/-- Extract just the physical kernel-reading half of the accepted original
§6.59, without its scalar/Rado width budget or already injective Gale
supplier. It is now usable on the non-integral §6.117 three-direction branch.
All B+1+uB+u+(B-H) original pairs are present. One read, one fixed aux mark
list, and one raw family z are used for all distinguished owners i. -/
theorem u2_original_physical_all_rank_many_marks_put_every_single_distinguished_owners_true_polar_in_its_corresponding_actual_postcut_plane_with_one_common_linear_injective_owner_read_dec27
 {B H u:ℕ}(v:Fin (B+1)→ℂ)(hv:Function.Injective v)
 (ω:M2OwnerVars6592135 (B+1) H→ℂ)(p:(Unit⊕Fin H)↪Fin (B+1))
 (hp:IsUnit (((u2SmallActualFM1357.map (eval ω)).submatrix p _root_.id).det))
 (z:U2CutRaw1314 B u 0→ℂ)(g:Fin (B+1))
 (geo:∀l:Fin u,∃(θ:Fin B→ℂ)(bas:Basis (Fin B) ℂ (ker (u2OriginalSumCovector1254 ℂ B))) (Y:Fin (B+1)→ℂ),
  (∀i,u2EntireOriginalL1342 z (.inl l) (bas i).val=θ i • (bas i).val) ∧
    Y-u2EntireOriginalL1342 z (.inl l) Y=Pi.single g 1 ∧ u2OriginalSumCovector1254 ℂ B Y=1):
 let S:=M2PartialLabels6592135 (B+1) u u ⊕ ((Set.range p)ᶜ:Set (Fin (B+1)))
 Fintype.card S=B+1+u*B+u+((B+1)-(H+1)) ∧
 ∃(px:S→M2TrueAxis6592135 u→ℂ)(py:S→Fin (B+1)→ℂ)
  (read:(Fin (B+1)→M2TrueAxis6592135 u→ℂ)→ₗ[ℂ](M2OwnerOut6592135 (B+1) H→ℂ)),
  ∀i:Fin (B+1),∀F:Fin (B+1)→M2TrueAxis6592135 u→ℂ,
  Nodal.Ann px py (.inl (.inl i)) F→
  ∃t:Fin H→ℂ,
  (∀j,read F j=∑l,eval ω (m2PhysOwnerGen6592135 v i l j)*t l) ∧
  (∀l:Fin u,∑j,((Pi.single g 1:Fin (B+1)→ℂ) j+eval z (u2RawCutVector1314 (.inl l) i j))*
     (∑h,(ω (.inr (j,h))-ω (.inr (i,h)))*t h)=0) ∧
  (read F=0→F=0):=by
 classical
 intro S
 let g0:Fin (B+1)→ℂ:=Pi.single g 1
 choose θ bas Y eig anc norm using geo
 let β:=u2OriginalSumCovector1254 ℂ B
 have βi(i:Fin (B+1)):β (Pi.single i 1)=1:=by change (∑j,(Pi.single i 1:Fin (B+1)→ℂ) j)=1;simp [Pi.single_apply]
 let L(i:Fin u):=u2EntireOriginalL1342 z (.inl i)
 let π:=Function.Embedding.refl (Fin u)
 let w(j:Fin (B+1)):=ω (.inl j)
 let ox:=m2PartialXLarge6592135 π w v θ
 let oy:=m2PartialYLarge6592135 (b:=B+1) (f:=u) (u:=u) (fun t i=>(bas t i).val) Y
 let M:=u2SmallActualFM1357.map (eval ω)
 let zeroA:M2TrueAxis6592135 u:=.inl (0:Fin 3)
 obtain ⟨c,ys,_left,ysSize,collect⟩:=u2_small_d_all_extra_original_marks_iff_same_source1356 M p hp zeroA ox oy
 let x:S→M2TrueAxis6592135 u→ℂ:=Sum.elim ox (fun _=>Pi.single zeroA 1)
 let y:S→Fin (B+1)→ℂ:=Sum.elim oy ys
 let free:Fin 0→Fin u:=Fin.elim0
 have cover(t:Fin u):(∃i,π i=t)∨∃i,free i=t:=.inl ⟨t,rfl⟩
 let read:=m2LargeCommonRead6592135 free L g0
 let pair:((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin 0→ℂ)→ₗ[ℂ]((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ)):=LinearMap.fst ℂ _ _
 let common:=(u2SameSmallFRead1358 c).comp (pair.comp read)
 refine ⟨?_,x,y,common,?_⟩
 · simp only [S,Fintype.card_sum,ysSize,M2PartialLabels6592135,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Nat.add_sub_cancel]
   omega
 · intro i F ann
   let R:=(read F).1.1
   let Q:=(read F).1.2
   have both:=(collect (.inl i) F).mp ann
   have eqF:R=M*ᵥ(c R):=both.2
   have rr:=m2_large_ann_joint_recovery6592135 π free cover v w hv θ β (fun t=>bas t) L g0 (βi g) βi eig Y anc norm i F both.1
   let t:Fin H→ℂ:=fun a=>c R (.inr a)
   have use:=u2_same_original_read_supplies_every_small_d_matrix_column1417 v ω i c R Q eqF rr.1 (fun j=>by simpa only[w,div_eq_mul_inv] using rr.2.1 j)
   refine ⟨t,use.2.1,?_,?_⟩
   · intro l
     have eqcol(j):L l (Pi.single i 1) j=eval z (u2RawCutVector1314 (.inl l) i j):=u2_actual_L_columns_are_the_evaluated_polynomials1342 z (.inl l) i j
     have row:(∑j,(g0 j+L l (Pi.single i 1) j)*R j)=0:=rr.2.2.2.1 l
     simpa only [eqcol,use.1,g0,t] using row
   · intro hc
     have zc:t=0:=by
       funext h
       exact congrFun hc (.inr (.inl h))
     have n:=use.2.2 zc
     apply rr.2.2.2.2
     exact Prod.ext (Prod.ext n.1 n.2) (by funext v;exact Fin.elim0 v)
end
end RectangularH3.Gale
