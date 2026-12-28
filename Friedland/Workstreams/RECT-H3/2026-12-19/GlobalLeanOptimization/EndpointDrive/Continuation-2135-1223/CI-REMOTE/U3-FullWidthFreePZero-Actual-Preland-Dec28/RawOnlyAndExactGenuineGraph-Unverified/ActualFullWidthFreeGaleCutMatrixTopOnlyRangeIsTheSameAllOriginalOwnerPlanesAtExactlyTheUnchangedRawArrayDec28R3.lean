import ActualFullWidthFreePZeroAllOwnerSpacesReadFromOneRawAnchorAndFreeArrayWithExactSenderAndReceiverAndAllDirectionsDec28R2

namespace RectangularH3.Gale.Actual6110
open Matrix MvPolynomial Module LinearMap Submodule
open scoped BigOperators Classical
noncomputable section

/-- Literal full-f Gale polynomial graph 1314. Top includes all R,Q,free
rows, bottom each true owner coordinate and anchor. -/
def nativeFreeActualGraphDec28 {B u f n:ℕ}
    (e:Fin n→Fin (B+1))(v:Fin (B+1)→ℂ):
    Matrix (U2CutRows1314 n 1 (B+1) u f) (Fin n×Fin (B+1))
      (MvPolynomial (U2CutRaw1314 B u f) ℂ):=
  u2GenuineCutMatrix1314 e (fun (_:Fin 1) _=>1) v (Pi.single 0 1)

/-- Insert the real physical vector into the original R,Q,free rows,
zero into every owner/anchor constraint. -/
def nativeFreeTopOnlyDec28 {B u f E n:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f):
    (Fin E→ℂ)→ₗ[ℂ](U2CutRows1314 n 1 (B+1) u f→ℂ) where
  toFun:=fun x q=>match q with
    | .inl _=>0
    | .inr (.inl _)=>0
    | .inr (.inr (.inl (_,j)))=>x (ord.symm (.inl j))
    | .inr (.inr (.inr (.inl (_,j))))=>x (ord.symm (.inr (.inl j)))
    | .inr (.inr (.inr (.inr (_,l))))=>x (ord.symm (.inr (.inr l)))
  map_add':=by
    intro x y
    funext q
    rcases q with j|j|⟨p,j⟩|⟨p,j⟩|⟨p,l⟩
    · exact (zero_add (0:ℂ)).symm
    · exact (zero_add (0:ℂ)).symm
    · rfl
    · rfl
    · rfl
  map_smul':=by
    intro a x
    funext q
    rcases q with j|j|⟨p,j⟩|⟨p,j⟩|⟨p,l⟩
    · exact (smul_zero (a:ℂ)).symm
    · exact (smul_zero (a:ℂ)).symm
    · rfl
    · rfl
    · rfl

theorem nativeFreeTopOnlyIsInjectiveDec28 {B u f E n:ℕ}
    (ord:Fin E≃Real6110Outputs1606 (B+1) f):
    Function.Injective (nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord):=by
  intro x y eq
  funext j
  obtain ⟨q,rfl⟩:=ord.symm.surjective j
  rcases q with h|h|l
  · exact congrFun eq (.inr (.inr (.inl (0,h))))
  · exact congrFun eq (.inr (.inr (.inr (.inl (0,h)))))
  · exact congrFun eq (.inr (.inr (.inr (.inr (0,l)))))

/-- All five exact rows on arbitrary unknowns. Later rank and top-only
consumers use the same single row identity proof, with no re-evaluation. -/
theorem nativeFreeActualGraphAllFiveRowEvaluationsDec28
    {B u f n:ℕ}(e:Fin n→Fin (B+1))(v:Fin (B+1)→ℂ)
    (raw:U2CutRaw1314 B u f→ℂ)(R:Fin n×Fin (B+1)→ℂ):
    let val:=fun l i j=>eval raw (u2RawCutVector1314 l i j)
    let M:=(nativeFreeActualGraphDec28 (u:=u) (f:=f) e v).map (eval raw)
    (∀i:Fin n,M.mulVec R (.inl i)=R (i,e i)) ∧
    (∀(l:Fin u)(i:Fin n),M.mulVec R (.inr (.inl (l,i)))=
      ∑j,((Pi.single (0:Fin (B+1)) (1:ℂ):Fin (B+1)→ℂ) j+val (.inl l) (e i) j)*R (i,j)) ∧
    (∀(p:Fin 1)(j:Fin (B+1)),M.mulVec R (.inr (.inr (.inl (p,j))))=∑i,R (i,j)) ∧
    (∀(p:Fin 1)(j:Fin (B+1)),M.mulVec R (.inr (.inr (.inr (.inl (p,j)))))=
       ∑i, (-(v (e i)+v j))*R (i,j)) ∧
    (∀(p:Fin 1)(l:Fin f),M.mulVec R (.inr (.inr (.inr (.inr (p,l)))))=
       ∑i,∑j,val (.inr l) (e i) j*R (i,j)):=by
  classical
  intro val M
  have r0(i:Fin n):M.mulVec R (.inl i)=R (i,e i):=by
    simp [M,nativeFreeActualGraphDec28,u2GenuineCutMatrix1314,Matrix.mulVec,dotProduct,apply_ite,ite_mul]
  have r1(l:Fin u)(i:Fin n):M.mulVec R (.inr (.inl (l,i)))=
      ∑j,((Pi.single (0:Fin (B+1)) (1:ℂ):Fin (B+1)→ℂ) j+val (.inl l) (e i) j)*R (i,j):=by
    simp [M,nativeFreeActualGraphDec28,u2GenuineCutMatrix1314,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,val,apply_ite,ite_mul]
  have r2(p:Fin 1)(j:Fin (B+1)):M.mulVec R (.inr (.inr (.inl (p,j))))=∑i,R (i,j):=by
    simp [M,nativeFreeActualGraphDec28,u2GenuineCutMatrix1314,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,apply_ite,ite_mul]
  have r3(p:Fin 1)(j:Fin (B+1)):M.mulVec R (.inr (.inr (.inr (.inl (p,j)))))=
      ∑i, (-(v (e i)+v j))*R (i,j):=by
    simp [M,nativeFreeActualGraphDec28,u2GenuineCutMatrix1314,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,apply_ite,ite_mul]
  have r4(p:Fin 1)(l:Fin f):M.mulVec R (.inr (.inr (.inr (.inr (p,l)))))=
      ∑i,∑j,val (.inr l) (e i) j*R (i,j):=by
    simp [M,nativeFreeActualGraphDec28,u2GenuineCutMatrix1314,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,val]
  exact ⟨r0,r1,r2,r3,r4⟩

/-- Extend the original 1314 homogeneous equations to arbitrary genuine
top target. All five literal row families are retained. -/
theorem nativeFreeActualGraphHitsTopOnlyExactlyWhenTheOriginalBottomCutsAndEveryAmbientOutputAgreeDec28
    {B u f E n:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (e:Fin n→Fin (B+1))(v:Fin (B+1)→ℂ)
    (raw:U2CutRaw1314 B u f→ℂ)
    (R:Fin n×Fin (B+1)→ℂ)(x:Fin E→ℂ):
    let val:=fun l i j=>eval raw (u2RawCutVector1314 l i j)
    ((nativeFreeActualGraphDec28 (u:=u) (f:=f) e v).map (eval raw)).mulVec R
       =nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord x ↔
      (∀i,R (i,e i)=0) ∧
      (∀l:Fin u,∀i,∑j,((Pi.single (0:Fin (B+1)) (1:ℂ):Fin (B+1)→ℂ) j+
                   val (.inl l) (e i) j)*R (i,j)=0) ∧
      (∀j,∑i,R (i,j)=x (ord.symm (.inl j))) ∧
      (∀j,∑i, (-(v (e i)+v j))*R (i,j)=x (ord.symm (.inr (.inl j)))) ∧
      (∀l:Fin f,∑i,∑j,val (.inr l) (e i) j*R (i,j)=x (ord.symm (.inr (.inr l)))):=by
  classical
  intro val
  let M:=(nativeFreeActualGraphDec28 (u:=u) (f:=f) e v).map (eval raw)
  obtain ⟨r0,r1,r2,r3,r4⟩:=nativeFreeActualGraphAllFiveRowEvaluationsDec28 e v raw R
  constructor
  · intro eq
    change M.mulVec R=nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord x at eq
    exact ⟨fun i=>(r0 i).symm.trans (congrFun eq _),
      fun l i=>(r1 l i).symm.trans (congrFun eq _),
      fun j=>(r2 0 j).symm.trans (congrFun eq _),
      fun j=>(r3 0 j).symm.trans (congrFun eq _),
      fun l=>(r4 0 l).symm.trans (congrFun eq _)⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩
    change M.mulVec R=nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord x
    funext q
    rcases q with i|⟨l,i⟩|⟨p,j⟩|⟨p,j⟩|⟨p,l⟩
    · exact (r0 i).trans (h0 i)
    · exact (r1 l i).trans (h1 l i)
    · exact (r2 p j).trans (h2 j)
    · exact (r3 p j).trans (h3 j)
    · exact (r4 p l).trans (h4 l)

/-- All three physical coordinate types of the same raw owner read. -/
theorem nativeFreeOriginalGraphAllCoordinatesDec28 {B u f E:ℕ}
    (ord:Fin E≃Real6110Outputs1606 (B+1) f)(v:Fin (B+1)→ℂ)
    (raw:U2CutRaw1314 B u f→ℂ)(i:Fin (B+1))
    (R:trueRow1606 (K:=ℂ) i):
    let A:=nativeFreeFullWidthOwnerReadDec28 ord v (nativeFreeRestrictionDec28 raw) i R
    (∀j,A (ord.symm (.inl j))=R.val j) ∧
    (∀j,A (ord.symm (.inr (.inl j)))= -(v i+v j)*R.val j) ∧
    (∀l:Fin f,A (ord.symm (.inr (.inr l)))=
            ∑j,eval raw (u2RawCutVector1314 (.inr l) i j)*R.val j):=by
  intro A
  have common(q:Real6110Outputs1606 (B+1) f):
     A (ord.symm q)=sameRealOwner1606 v (nativeFreeRestrictionDec28 raw) i R.val q:=by
    change sameRealOwner1606 v (nativeFreeRestrictionDec28 raw) i R.val (ord (ord.symm q))=_
    rw [ord.apply_symm_apply]
  refine ⟨fun j=>common (.inl j),fun j=>common (.inr (.inl j)),?_⟩
  intro l
  rw [common]
  change (∑j,eval (nativeFreeRestrictionDec28 raw) (u2RawCutVector1314 (.inr l) i j)*R.val j)=_
  exact Finset.sum_congr rfl (fun j _=>congrArg (fun a:ℂ=>a*R.val j)
      (nativeFreeRestrictionPreservesLiteralFreeColumnEvalDec28 raw l i j))

/-- On unrestricted raw owner coordinates, the same physical graph read.
No choice of kernel basis. Its R part is still the identity, so a nonzero
sender direction cannot be lost. -/
def nativeFreeActualUnrestrictedOwnerReadDec28 {B u f E:ℕ}
    (ord:Fin E≃Real6110Outputs1606 (B+1) f)(v:Fin (B+1)→ℂ)
    (raw:U2CutRaw1314 B u f→ℂ)(i:Fin (B+1)):
    (Fin (B+1)→ℂ)→ₗ[ℂ](Fin E→ℂ):=
  (nativeFreeFullWidthCoordDec28 ord).toLinearMap.comp
    (sameRealOwner1606 v (nativeFreeRestrictionDec28 raw) i)

theorem nativeFreeActualUnrestrictedOwnerReadIsInjectiveDec28
    {B u f E:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)(v:Fin (B+1)→ℂ)
    (raw:U2CutRaw1314 B u f→ℂ)(i:Fin (B+1)):
    Function.Injective (nativeFreeActualUnrestrictedOwnerReadDec28 ord v raw i):=
  (nativeFreeFullWidthCoordDec28 ord).injective.comp
    (original6110_owner_graph_uses_all_its_original_R_Q_and_free_rows1606 v
      (nativeFreeRestrictionDec28 raw) i).1

/-- Read a single true raw preimage of the original top-only graph into
its genuine owner vectors. The exact all-owner sum comes from this SAME
preimage; later p0 all-direction rank checks reuse this one proof. -/
theorem nativeFreeActualTopOnlyInputReadsAllPhysicalOwnersAndExactlyItsTargetDec28
    {B u f E n:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (e:Fin n→Fin (B+1))(v:Fin (B+1)→ℂ)(raw:U2CutRaw1314 B u f→ℂ)
    (R:Fin n×Fin (B+1)→ℂ)(x:Fin E→ℂ)
    (eq:((nativeFreeActualGraphDec28 (u:=u) (f:=f) e v).map (eval raw)).mulVec R=
       nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord x):
    let F(i:Fin n):=nativeFreeActualUnrestrictedOwnerReadDec28 ord v raw (e i) (fun j=>R (i,j))
    (∀i,F i∈nativeFreeActualCutPolarDec28 ord v raw (e i)) ∧ (∑i,F i)=x ∧
       (R≠0→F≠0):=by
  classical
  intro F
  let A(i:Fin n):trueRow1606 (K:=ℂ) (e i)→ₗ[ℂ](Fin E→ℂ):=
      nativeFreeFullWidthOwnerReadDec28 ord v (nativeFreeRestrictionDec28 raw) (e i)
  let C(i:Fin n):trueRow1606 (K:=ℂ) (e i)→ₗ[ℂ](Fin u→ℂ):=
      nativeFreeActualAnchorRowsDec28 raw (e i)
  let K(i:Fin n):=nativeFreeActualCutPolarDec28 ord v raw (e i)
  have spec (R:Fin n×Fin (B+1)→ℂ)(x:Fin E→ℂ):=
     nativeFreeActualGraphHitsTopOnlyExactlyWhenTheOriginalBottomCutsAndEveryAmbientOutputAgreeDec28 ord e v raw R x
  obtain ⟨bottom,anchors,rr,qq,ff⟩:=(spec R x).mp eq
  let t(i:Fin n):trueRow1606 (K:=ℂ) (e i):=⟨fun j=>R (i,j),by
    apply LinearMap.mem_ker.mpr
    exact bottom i⟩
  have tker(i:Fin n):t i∈(C i).ker:=by
    apply LinearMap.mem_ker.mpr
    funext l
    exact anchors l i
  have row(i:Fin n):A i (t i)∈K i:=⟨t i,tker i,rfl⟩
  have sums:(∑i:Fin n,A i (t i))=x:=by
    funext j
    obtain ⟨q,rfl⟩:=ord.symm.surjective j
    rcases q with h|h|l
    · rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl (fun i _=>(nativeFreeOriginalGraphAllCoordinatesDec28 ord v raw (e i) (t i)).1 h)).trans (rr h)
    · rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl (fun i _=>(nativeFreeOriginalGraphAllCoordinatesDec28 ord v raw (e i) (t i)).2.1 h)).trans (qq h)
    · rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl (fun i _=>(nativeFreeOriginalGraphAllCoordinatesDec28 ord v raw (e i) (t i)).2.2 l)).trans (ff l)
  have eqF(i:Fin n):F i=A i (t i):=rfl
  refine ⟨fun i=>by rw [eqF];exact row i,?_,?_⟩
  · exact (Finset.sum_congr rfl (fun i _=>eqF i)).trans sums
  · intro nonzero zero
    apply nonzero
    funext p
    have h:nativeFreeActualUnrestrictedOwnerReadDec28 ord v raw (e p.1) (fun j=>R (p.1,j))=0:=
      congrFun zero p.1
    have z:(fun j=>R (p.1,j))=0:=
      nativeFreeActualUnrestrictedOwnerReadIsInjectiveDec28 ord v raw (e p.1)
        (h.trans (map_zero _).symm)
    exact congrFun z p.2

/-- At every pre- or post-regular raw L, no arbitrary auxiliary plane:
the top-only range equals the sum of the selected true physical polars. -/
theorem nativeFreeActualGraphTopOnlyRangeEqualsTheCompleteSelectedOriginalOwnerPolarSumDec28
    {B u f E n:ℕ}(ord:Fin E≃Real6110Outputs1606 (B+1) f)
    (e:Fin n→Fin (B+1))(v:Fin (B+1)→ℂ)(raw:U2CutRaw1314 B u f→ℂ):
    let M:=(nativeFreeActualGraphDec28 (u:=u) (f:=f) e v).map (eval raw)
    let K:=fun i:Fin n=>nativeFreeActualCutPolarDec28 ord v raw (e i)
    M.mulVecLin.range.comap (nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord)=Finset.univ.sup K:=by
  classical
  intro M K
  let ins:=nativeFreeTopOnlyDec28 (u:=u) (n:=n) ord
  let A(i:Fin n):trueRow1606 (K:=ℂ) (e i)→ₗ[ℂ](Fin E→ℂ):=
      nativeFreeFullWidthOwnerReadDec28 ord v (nativeFreeRestrictionDec28 raw) (e i)
  let C(i:Fin n):trueRow1606 (K:=ℂ) (e i)→ₗ[ℂ](Fin u→ℂ):=
      nativeFreeActualAnchorRowsDec28 raw (e i)
  have spec (R:Fin n×Fin (B+1)→ℂ)(x:Fin E→ℂ):=
     nativeFreeActualGraphHitsTopOnlyExactlyWhenTheOriginalBottomCutsAndEveryAmbientOutputAgreeDec28 ord e v raw R x
  apply le_antisymm
  · rintro x ⟨R,eq⟩
    let F(i:Fin n):=nativeFreeActualUnrestrictedOwnerReadDec28 ord v raw (e i) (fun j=>R (i,j))
    obtain ⟨mem,sum,_⟩:=nativeFreeActualTopOnlyInputReadsAllPhysicalOwnersAndExactlyItsTargetDec28 ord e v raw R x eq
    change (∀i,F i∈K i) at mem
    change (∑i,F i)=x at sum
    rw [←sum]
    exact (Finset.univ.sup K).sum_mem (fun i _=>(Finset.le_sup (f:=K) (Finset.mem_univ i)) (mem i))
  · apply Finset.sup_le
    intro i _
    rintro x ⟨t,ht,rfl⟩
    change t∈(C i).ker at ht
    let R:Fin n×Fin (B+1)→ℂ:=fun p=>if p.1=i then t.val p.2 else 0
    have rc(j:Fin (B+1)):R (i,j)=t.val j:=if_pos rfl
    have rz(k:Fin n)(hk:k≠i)(j:Fin (B+1)):R (k,j)=0:=if_neg hk
    change A i t∈M.mulVecLin.range.comap ins
    refine ⟨R,?_⟩
    change M.mulVec R=ins (A i t)
    apply (spec R (A i t)).mpr
    have hrows:(∀j:Fin (B+1),A i t (ord.symm (.inl j))=t.val j) ∧
      (∀j:Fin (B+1),A i t (ord.symm (.inr (.inl j)))= -(v (e i)+v j)*t.val j) ∧
      (∀l:Fin f,A i t (ord.symm (.inr (.inr l)))=
                 ∑j,eval raw (u2RawCutVector1314 (.inr l) (e i) j)*t.val j):=
       nativeFreeOriginalGraphAllCoordinatesDec28 ord v raw (e i) t
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro k
      by_cases h:k=i
      · subst k
        exact (rc (e i)).trans (LinearMap.mem_ker.mp t.property)
      · exact rz k h _
    · intro l k
      by_cases h:k=i
      · subst k
        change (∑j,((Pi.single (0:Fin (B+1)) (1:ℂ):Fin (B+1)→ℂ) j+
             eval raw (u2RawCutVector1314 (.inl l) (e i) j))*R (i,j))=0
        simp_rw [rc]
        exact congrFun (LinearMap.mem_ker.mp ht) l
      · simp only [rz k h,mul_zero,Finset.sum_const_zero]
    · intro j
      rw [Finset.sum_eq_single i]
      · exact (rc j).trans (hrows.1 j).symm
      · intro k _ h;exact rz k h j
      · intro hn;exact False.elim (hn (Finset.mem_univ _))
    · intro j
      rw [Finset.sum_eq_single i]
      · exact (congrArg (fun a:ℂ=> -(v (e i)+v j)*a) (rc j)).trans (hrows.2.1 j).symm
      · intro k _ h;rw [rz k h,mul_zero]
      · intro hn;exact False.elim (hn (Finset.mem_univ _))
    · intro l
      rw [Finset.sum_eq_single i]
      · rw [←hrows.2.2 l]
        exact Finset.sum_congr rfl (fun j _=>congrArg (fun a:ℂ=>eval raw (u2RawCutVector1314 (.inr l) (e i) j)*a) (rc j))
      · intro k _ h;simp only [rz k h,mul_zero,Finset.sum_const_zero]
      · intro hn;exact False.elim (hn (Finset.mem_univ _))

end
end RectangularH3.Gale.Actual6110
