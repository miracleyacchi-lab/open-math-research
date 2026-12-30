import FBV4LocalOriginalTemplateV4_2039
import FBV4LocalSelectedIntoFull
import FBSingletonActualFiniteV2

/- True singleton-source distinct-block actual local witness.  The
   symbolic grouped source proof is transported only by coordinate
   bijections to the exact original flat template, with actual receiver
   fixed mark A1 in the distinct marked case. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section

/-- Exact standard Cartesian target coordinate flattening used in the
    original integer certificate. Finite proof only of bijective indices,
    no rank data. -/
noncomputable def v4RecvEquiv (p:Fin 19):LD p≃LA p×LBdst p:=
  Equiv.ofBijective (fun j=>(v4localRecvA p j,v4localRecvB p j)) (by
    fin_cases p <;> decide +kernel)

theorem v4_singleton_distinct_local (p:Fin 19)
    (width:(v4ls p).width=1) (unmark:(v4ls p).marked=0) (same:v4lsame p=false)
    (d T:Nat) (hd:0<d) (hT:0<T)
    (fit:d*T≤v4lNo p) (free:v4lNo p-d=v4la p-6)
    (tf:T-1≤v4la p-6) (hg:(v4lt p).height≤T*(v4lt p).width)
    (hp:0<v4la p*(v4lt p).width-(v4lt p).height) : V4LocalWitness p := by
  classical
  let a:=v4la p
  let m:=(v4lt p).width
  let g:=(v4lt p).height
  let n:=v4lNo p
  have a6:6≤a:=(v4l_shape_gates p).1
  let owner:Fin a:=⟨v4lCp p,(v4l_shape_gates p).2.2.2.2.2.2.1⟩
  have ho:owner.val<6:=by simp [owner,v4lCp,same]
  let b0:Fin m:=⟨0,(v4l_shape_gates p).2.2.1⟩
  let markOpt:Option (Fin m):=if (v4lt p).marked=1 then some b0 else none
  obtain ⟨X,rad,radInj,radFix,onto⟩:=singleton_distinct_finite_ambient (K:=ℂ)
    (a:=a) (k:=6) (N:=n) (d:=d) (T:=T) (m:=m) (g:=g) (by decide) a6 hd hT fit free tf hg hp owner ho markOpt
  have uCard:v4lU p=a-6:=by simp [v4lU,a,width,unmark]
  have pCard:v4lP p=a*m-g:=by
    have bit: (v4lt p).marked≤1:=(v4l_shape_gates p).2.2.2.2.1
    dsimp [v4lP,v4lNr,a,m,g] at *
    omega
  let eU:LU p≃Fin (a-6):=Fin.castIso uCard
  let eP:LP p≃Fin (a*m-g):=Fin.castIso pCard
  let rx:LOdst p→LA p→ℂ:=fun l j=>if j=(rad ⟨l.val,by
    have h:=l.isLt;dsimp [v4lNr,a,m,g] at *;omega⟩).1 then 1 else 0
  let ry:LOdst p→LBdst p→ℂ:=fun l j=>if j=(rad ⟨l.val,by
    have h:=l.isLt;dsimp [v4lNr,a,m,g] at *;omega⟩).2 then 1 else 0
  let D:V4LocalFactors p:=⟨X,fun _ _=>1,rx,ry,by intro l l' h he;rw [same] at he;cases he,
    by intro l l' b b' h h' he;rw [same] at he;cases he⟩
  let A0:Matrix (LOsrc p) (Fin (a-6)) ℂ:=fun l f=>X l ⟨6+f.val,by omega⟩*1
  let B0:Matrix (Fin (a*m-g)) (LA p×LBdst p) ℂ:=fun l t=>if t=rad l then 1 else 0
  let C0:LOsrc p×LBdst p→Matrix (LOsrc p) (LA p×LBdst p) ℂ:=
    fun q l t=>if l=q.1 then X q.1 t.1*(if t.2=q.2 then 1 else 0) else 0
  have re:=augmented_reindex_actual (Equiv.refl (LOsrc p)) eU eP (v4RecvEquiv p)
    (Equiv.refl (LOsrc p×LBdst p)) A0 B0 C0 onto
  have aRead:A0.submatrix id eU=v4localA p D := by
    ext l u
    have hval:(eU u).val=u.val:=rfl
    simp [A0,v4localA,D,v4localFreeA,width,unmark,hval]
  have bRead:B0.submatrix eP (v4RecvEquiv p)=v4localB p D := by
    ext l j
    by_cases h:l.val<v4lNr p
    · have el:eP l=⟨l.val,by have z:=l.isLt;rw [pCard] at z;exact z⟩ :=by apply Fin.ext;rfl
      rw [show v4localB p D l j=rx ⟨l.val,h⟩ (v4localRecvA p j)*ry ⟨l.val,h⟩ (v4localRecvB p j) by simp [v4localB,h,D]]
      change (if (v4localRecvA p j,v4localRecvB p j)=rad (eP l) then 1 else 0)=_
      rw [el]
      simp [rx,ry,Prod.ext_iff,ite_and,mul_ite,ite_mul]
    · have bit:(v4lt p).marked=1:=by
        have z:=l.isLt
        have q:=(v4l_shape_gates p).2.2.2.2.1
        dsimp [v4lP] at z
        omega
      have last:eP l=⟨a*m-g-1,by omega⟩:=by
        apply Fin.ext
        change l.val=a*m-g-1
        have q:=l.isLt
        dsimp [v4lP,v4lNr,a,m,g] at *
        omega
      have fixed:=radFix b0 (by simp [markOpt,bit])
      change (if (v4localRecvA p j,v4localRecvB p j)=rad (eP l) then 1 else 0)=_
      rw [last,fixed]
      -- The original flattened receiver mark is exactly cp*m at local B0.
      have read:(v4localRecvA p j,v4localRecvB p j)=(owner,b0) ↔ j.val=v4lCp p*m := by
        constructor
        · intro h0
          have ha:=congrArg (fun t:LA p×LBdst p=>t.1.val) h0
          have hb:=congrArg (fun t:LA p×LBdst p=>t.2.val) h0
          have hd:=Nat.div_add_mod j.val m
          change j.val/m=v4lCp p at ha
          change j.val%m=0 at hb
          rw [ha,hb,add_zero,mul_comm] at hd
          exact hd.symm
        · intro h0
          apply Prod.ext <;> apply Fin.ext
          · change j.val/m=v4lCp p
            rw [h0,Nat.mul_div_cancel _ (by exact Nat.pos_of_ne_zero (by have :=(v4l_shape_gates p).2.2.1;omega))]
          · change j.val%m=0
            rw [h0,Nat.mul_mod_right]
      simp [v4localB,h,read]
  have cRead (q:LOsrc p×LBdst p):(C0 q).submatrix id (v4RecvEquiv p)=v4localCorr p D (.inl q):=rfl
  rw [show A0.submatrix (Equiv.refl (LOsrc p)) eU=v4localA p D from aRead,bRead] at re
  simp_rw [Equiv.refl_apply,cRead] at re
  refine ⟨D,?_⟩
  exact v4_selected_into_full_ambient _ _ _ _ _ (fun q=>v4localCorr p D (.inl q)) Sum.inl rfl rfl (fun _=>rfl) re

-- Actual 7 distinct singleton-source pair shapes with positive d (no
-- rank scans). Exact dimension/T gates only. Pair6 d=0 separate below.
theorem v4_local_pair3_distinct:V4LocalWitness 3 :=v4_singleton_distinct_local 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 7
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair12_distinct:V4LocalWitness 12 :=v4_singleton_distinct_local 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 8
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair14_distinct:V4LocalWitness 14 :=v4_singleton_distinct_local 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair15_distinct:V4LocalWitness 15 :=v4_singleton_distinct_local 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) 3 4
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair16_distinct:V4LocalWitness 16 :=v4_singleton_distinct_local 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 8
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem v4_local_pair17_distinct:V4LocalWitness 17 :=v4_singleton_distinct_local 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms v4_singleton_distinct_local
#print axioms v4_local_pair3_distinct
#print axioms v4_local_pair12_distinct
#print axioms v4_local_pair14_distinct
#print axioms v4_local_pair15_distinct
#print axioms v4_local_pair16_distinct
#print axioms v4_local_pair17_distinct
end
end RectangularH3.FBOriginalV24
