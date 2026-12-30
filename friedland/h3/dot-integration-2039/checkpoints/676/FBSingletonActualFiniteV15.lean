import FBSingletonGateShapesV14

/- Source candidate: instantiate the actual distinct singleton-source
   geometry on literal Fin indices. The receiver marked row, if present,
   is the original last radial label and is a genuine complement cell.
   Only bijective reindexing is used to return to the original local chart. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K:Type*} [Field K]

theorem singleton_distinct_finite_ambient {a k N d T m g:ℕ}
    (k2:2≤k) (ka:k≤a) (hd:0<d) (hT:0<T) (hfit:d*T≤N)
    (hfree:N-d=a-k) (_tfree:T-1≤a-k) (hg:g≤T*m) (hp:0<a*m-g)
    (owner:Fin a) (ho:owner.val<k) (bFixed:Option (Fin m)) :
    ∃ (X:Fin N→Fin a→K) (rad:Fin (a*m-g)→Fin a×Fin m),
      Function.Injective rad ∧
      (∀ b, bFixed=some b → rad ⟨a*m-g-1,by omega⟩=(owner,b)) ∧
      let A0:Matrix (Fin N) (Fin (a-k)) K:=fun o f=>X o ⟨k+f.val,by omega⟩*1
      let Rb:Matrix (Fin (a*m-g)) (Fin a×Fin m) K:=fun p t=>if t=rad p then 1 else 0
      let C:(Fin N×Fin m)→Matrix (Fin N) (Fin a×Fin m) K:=
        fun p o t=>if o=p.1 then X p.1 t.1*(if t.2=p.2 then 1 else 0) else 0
      ∀ R:Matrix (Fin N) (Fin a×Fin m) K,
        ∃ V:Matrix (Fin (a-k)) (Fin a×Fin m) K,
        ∃ Y:Matrix (Fin N) (Fin (a*m-g)) K,
        ∃ l:Fin N×Fin m→K,A0*V+Y*Rb+(∑ p,l p•C p)=R := by
  classical
  let g0:Fin d:=⟨0,hd⟩
  let J:=Fin (T-1)
  let Z:=Fin (N-d*T)
  let Rows:=GroupSourceRows (Fin d) J Z
  let Tail:=GroupTailRows (Fin d) J Z g0
  obtain ⟨cardRows,cardTail⟩:=singleton_group_cardinalities hd hT hfit hfree g0
  have eo:Fintype.card (Fin N)=Fintype.card Rows:=by rw [Fintype.card_fin];exact cardRows.symm
  let eN:Fin N≃Rows:=Fintype.equivOfCardEq eo
  let tail:=singletonTailActual g0 ka cardTail
  let eU:Fin (a-k)≃Tail:=(Fintype.equivOfCardEq (cardTail.trans (Fintype.card_fin _).symm)).symm
  let ownerK:Fin k:=⟨owner.val,ho⟩
  obtain ⟨marker,hm,hdiff⟩:=singletonOtherMarker k2 ka ownerK
  have diff:marker≠owner:=fun e=>hdiff (congrArg Fin.val e)
  have notTail (f:Tail):tail f≠marker:=by
    intro eq
    have hh:=singletonTailActual_ge g0 ka cardTail f
    change k≤(tail f).val at hh
    rw [eq] at hh
    omega
  let sel:=singletonSelActual hT hg
  let rs:=singletonReceiverSelection g0 tail marker notTail sel
  let _ : Fintype (Unselected rs) := Fintype.ofFinite _
  have avoid (b:Fin m) (e:Fin g):rs e≠(owner,b):=
    singletonReceiverFixedAvoided g0 ka cardTail hT hg marker hm owner ho diff b e
  have cRad:Fintype.card (Unselected rs)=a*m-g:=by
    have h:=Fintype.card_congr (receiverCoordEquiv rs)
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    omega
  let eP0:Fin (a*m-g)≃Unselected rs:=Fintype.equivOfCardEq ((Fintype.card_fin _).trans cRad.symm)
  let last:Fin (a*m-g):=⟨a*m-g-1,by omega⟩
  have label:∃ eP:Fin (a*m-g)≃Unselected rs,∀ b,bFixed=some b→(eP last).val=(owner,b):=by
    cases h:bFixed with
    | none=> exact ⟨eP0,by intro b eq;cases eq⟩
    | some b=>
      let c:Unselected rs:=⟨(owner,b),fun e=>avoid b e⟩
      obtain ⟨eP,ep⟩:=equiv_prescribed_label eP0 last c
      refine ⟨eP,?_⟩
      intro b' eq
      have hh:b=b':=Option.some.inj eq
      rw [←hh,ep]
  obtain ⟨eP,eMark⟩:=label
  let X0:=singletonSourceX (K:=K) g0 tail marker
  let X:Fin N→Fin a→K:= fun o=>X0 (eN o)
  let rad:Fin (a*m-g)→Fin a×Fin m:=fun p=>(eP p).val
  have radInj:Function.Injective rad:=fun i j h=>eP.injective (Subtype.ext h)
  refine ⟨X,rad,radInj,eMark,?_⟩
  have aug:=singleton_actual_distinct_augmentation (K:=K) g0 tail marker notTail sel
  let A0:Matrix Rows Tail K:=fun l f=>X0 l (tail f)*1
  let Rb:Matrix (Unselected rs) (Fin a×Fin m) K:=(receiverRadial rs).transpose
  let C:Rows×Fin m→Matrix Rows (Fin a×Fin m) K:=singletonOrdinaryB X0
  let eD:=Equiv.refl (Fin a×Fin m)
  let eH:Fin N×Fin m≃Rows×Fin m:=eN.prodCongr (Equiv.refl _)
  have onto:=augmented_reindex_actual eN eU eP eD eH A0 Rb C aug
  have actualTail (f:Fin (a-k)):tail (eU f)=⟨k+f.val,by omega⟩:=by
    let q:Tail≃Fin (a-k):=Fintype.equivOfCardEq (cardTail.trans (Fintype.card_fin _).symm)
    have he:q (eU f)=f:=q.apply_symm_apply f
    apply Fin.ext
    change k+(q (eU f)).val=k+f.val
    rw [he]
  have aq:A0.submatrix eN eU=(fun (o:Fin N) (f:Fin (a-k))=>X o ⟨k+f.val,by omega⟩*1):=by
    ext o f
    change X0 (eN o) (tail (eU f))*1=X o ⟨k+f.val,by omega⟩*1
    rw [actualTail]
  have bq:Rb.submatrix eP eD=(fun (p:Fin (a*m-g)) (t:Fin a×Fin m)=>if t=rad p then 1 else 0):=by
    ext p t
    rfl
  have cq (i:Fin N×Fin m):(C (eH i)).submatrix eN eD=
      (fun o t=>if o=i.1 then X i.1 t.1*(if t.2=i.2 then 1 else 0) else 0):=by
    ext o t
    simp [C,eH,eD,X,singletonOrdinaryB]
  rw [aq,bq] at onto
  simp_rw [cq] at onto
  exact onto

#print axioms singleton_distinct_finite_ambient
end
end RectangularH3.FBOriginalV24
