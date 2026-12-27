import U2OneLiteralSourceSpecializationIsInjectiveOnTheWholeTrueSmallOwnerKernelDec25
import U2SameRealSmallDefectReadRecoversBothWholeFamiliesOfCoordinates1225
import U2AllTrueRegularMarksAndOriginalFullRankAtOneChart1225
import U2AllTruePhysicalOwnersReadTheOriginalPencil1225
import U2OriginalAxisRelabelOfTheTruePhysicalPeriod1225
namespace RectangularH3.Gale
open Matrix MvPolynomial Module LinearMap
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
/-- Literal 6.108/6.109 marks when there are NO unanchored L rows.
Besides the b original, u*(b-1) eigenpairs and u anchors, the missing
b-f original radial pairs are present. All owners and Gale coefficients
use these very same lists, not similar lists with equal dimensions. -/
theorem u2_small_d_original_659_owner_group1418 {B H k n u d E r:ℕ}
    (hH:H=d+u) (hf:4≤H+1) (hb:H+1≤B+1) (hE:E=(B+1)+(H+1))
    (hk:0<k) (budget:d*n≤m2PaperB6592135 H E k n) (e:Fin n↪Fin (B+1))
    (room:B+1+u*B+u+((B+1)-(H+1))≤r)
    (v:Fin (B+1)→ℂ) (hv:Function.Injective v) (vn:∀j,v j≠0)
    (p:(Unit⊕Fin H)↪Fin (B+1)) (o:Fin E≃M2OwnerOut6592135 (B+1) H):
    M2TruePeriodGroup6592135 (3+u) (B+1) r k n := by
  classical
  let g:Fin (B+1):=0
  let g0:Fin (B+1)→ℂ:=Pi.single g 1
  have sg:(∑j,g0 j)=1:=by simp [g0,Pi.single_apply]
  obtain ⟨ω,hp,G,z0,hz⟩:=u2_literal_small_rado_test_has_an_injective_specialization1416 hH hf hb hE hk
    budget e v hv vn p o g0 sg
  let D:=u2OriginalSmallCut1410 (u:=u) ω v g0 e G
  obtain ⟨z,inj,geo⟩:=u2_one_point_has_native_rank_and_the_complete_eigen_roster1342 g D ⟨z0,hz⟩
  choose θ bas Y eig anc norm using geo
  let β:=u2OriginalSumCovector1254 ℂ B
  have βi(i:Fin (B+1)):β (Pi.single i 1)=1:=by change (∑j,(Pi.single i 1:Fin (B+1)→ℂ) j)=1;simp [Pi.single_apply]
  let L(i:Fin u):=u2EntireOriginalL1342 z (.inl i)
  let π:=Function.Embedding.refl (Fin u)
  let w(j:Fin (B+1)):=ω (.inl j)
  let ox:=m2PartialXLarge6592135 π w v (fun l=>θ (.inl l))
  let oy:=m2PartialYLarge6592135 (b:=B+1) (f:=u) (u:=u) (fun t i=>(bas (.inl t) i).val) (fun l=>Y (.inl l))
  let M:=u2SmallActualFM1357.map (eval ω)
  let zeroA:M2TrueAxis6592135 u:=.inl (0:Fin 3)
  obtain ⟨c,ys,_left,ysSize,collect⟩:=u2_small_d_all_extra_original_marks_iff_same_source1356
    M p hp zeroA ox oy
  let S:=M2PartialLabels6592135 (B+1) u u ⊕ ((Set.range p)ᶜ:Set (Fin (B+1)))
  let x:S→M2TrueAxis6592135 u→ℂ:=Sum.elim ox (fun _=>Pi.single zeroA 1)
  let y:S→Fin (B+1)→ℂ:=Sum.elim oy ys
  let em:Fin n↪S:=⟨fun i=>.inl (.inl (e i)),fun _ _ h=>e.injective (Sum.inl.inj (Sum.inl.inj h))⟩
  have sz:Fintype.card S≤Fintype.card (Fin r):=by
    simp only [S,Fintype.card_sum,ysSize,M2PartialLabels6592135,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_unit,Nat.add_sub_cancel] at *
    omega
  obtain ⟨pos⟩:=Function.Embedding.nonempty_of_card_le sz
  apply u2_actual_period_from_same_relabel1202 finSumFinEquiv pos em (fun p i=>G i p) x y
  let free:Fin 0→Fin u:=Fin.elim0
  have cov(t:Fin u): (∃i,π i=t) ∨ ∃i,free i=t:=.inl ⟨t,rfl⟩
  let read:=m2LargeCommonRead6592135 free L g0
  let pair:((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ))×(Fin 0→ℂ)→ₗ[ℂ]
      ((Fin (B+1)→ℂ)×(Fin (B+1)→ℂ)):=LinearMap.fst ℂ _ _
  let common:=(u2SameSmallFRead1358 c).comp (pair.comp read)
  intro F uses arms
  let R(i:Fin n):=(read (F i)).1.1
  let Q(i:Fin n):=(read (F i)).1.2
  have both(i):= (collect (.inl (e i)) (F i)).mp (uses i)
  have eqF(i):R i=M*ᵥ(c (R i)):= (both i).2
  have rr(i):=m2_large_ann_joint_recovery6592135 π free cov v w hv (fun t=>θ (.inl t)) β
    (fun t=>bas (.inl t)) L g0 (βi g) βi (fun t=>eig (.inl t)) (fun l=>Y (.inl l))
    (fun l=>anc (.inl l)) (fun l=>norm (.inl l)) (e i) (F i) (both i).1
  let X:Fin n×Fin H→ℂ:=fun a=>c (R a.1) (.inr a.2)
  have use(i):=u2_same_original_read_supplies_every_small_d_matrix_column1417 v ω (e i) c (R i) (Q i) (eqF i)
    (rr i).1 (fun j=>by simpa only [w,div_eq_mul_inv] using (rr i).2.1 j)
  have vanish:(D.map (eval z)).mulVec X=0:=by
    apply (u2_small_original_nullspace_at_every_raw_specialization1410 ω v g0 e G z X).mpr
    constructor
    · intro l i
      have eqcol(j): L l (Pi.single (e i) 1) j=eval z (u2RawCutVector1314 (.inl l) (e i) j):=
        u2_actual_L_columns_are_the_evaluated_polynomials1342 z (.inl l) (e i) j
      have raw:= (rr i).2.2.2.1 l
      have row:(∑j,(g0 j+L l (Pi.single (e i) 1) j)*R i j)=0:=raw
      simpa only [eqcol,(use i).1,X] using row
    · intro a b
      have old:(∑i,G i a • F i)=0:= by
        funext j t;simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using arms a j t
      have same: (∑i,G i a • common (F i))=0:=by simpa only [map_sum,map_smul,map_zero] using congrArg common old
      have coord(i):common (F i) b=∑h,eval ω (m2PhysOwnerGen6592135 v (e i) h b)*X (i,h):=
        (use i).2.1 b
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,coord] using congrFun same b
  have all:X=0:=inj (vanish.trans (Matrix.mulVec_zero _).symm)
  intro i
  have a:= (use i).2.2 (funext (fun h=>congrFun all (i,h)))
  apply (rr i).2.2.2.2
  exact Prod.ext (Prod.ext a.1 a.2) (by funext z;exact Fin.elim0 z)
#print axioms u2_small_d_original_659_owner_group1418
end
end RectangularH3.Gale
