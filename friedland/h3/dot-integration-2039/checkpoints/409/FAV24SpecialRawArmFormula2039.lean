import FAV24SpecialRawClasses2039

namespace RectangularH3.FA2039S
noncomputable section
variable {X Y : Type*}
/-- Exact splitting of a finite hybrid correction filter by its original
normal/special summand. -/
def sumSubtypeEquiv2039 (f : X⊕Y→Prop) :
    {z:X⊕Y//f z}≃{x:X//f (.inl x)}⊕{y:Y//f (.inr y)} where
  toFun z := by
    rcases z with ⟨z,h⟩
    rcases z with z|z
    · exact .inl ⟨z,h⟩
    · exact .inr ⟨z,h⟩
  invFun z := by
    rcases z with z|z
    · exact ⟨.inl z.val,z.2⟩
    · exact ⟨.inr z.val,z.2⟩
  left_inv := by rintro ⟨x,h⟩; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl
end

namespace RawOwnerPlan2039.RawClasses
variable {a b c r : ℕ} {P : RawOwnerPlan2039 a b r} (C : P.RawClasses)
noncomputable section

abbrev mark (h:P.Group) (u:Fin (P.groupSize h)) := P.system.flattenGroup ⟨h,u⟩
abbrev NArms (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) :=
  {p:C.classData.rates.Normal//P.system.dest p.val=g ∧ P.system.evalMark p.val=C.mark h u}
abbrev SArms (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) :=
  {p:(C.classData.ordered c).S//(C.classData.ordered c).dest p=g ∧ P.system.u p.val=C.mark h u}

def normalArmsEquiv (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) (hn:C.normal h=true) :
    C.NArms g h u≃{w:Fin (P.system.d (P.system.owner (C.mark h u)))//
      P.system.dest ⟨C.mark h u,w⟩=g} := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨⟨⟨v,w⟩,hv⟩,hd,he⟩
    change v=C.mark h u at he
    subst v
    exact ⟨w,hd⟩
  · intro w
    exact ⟨⟨⟨C.mark h u,w.val⟩,(C.normalRead h u).trans hn⟩,w.2,rfl⟩
  · rintro ⟨⟨⟨v,w⟩,hv⟩,hd,he⟩
    change v=C.mark h u at he
    subst v
    rfl
  · intro w
    rfl

theorem normalArmsCount (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) :
    Fintype.card (C.NArms g h u)=if C.normal h then P.rawArms g h u else 0 := by
  cases hn:C.normal h
  · have empty : IsEmpty (C.NArms g h u) := ⟨fun p=>by
      have he : p.val.val.1=C.mark h u := p.2.2
      have htrue : C.classData.normal p.val.val.1=true := p.val.2
      rw [he,C.normalRead h u,hn] at htrue
      contradiction⟩
    let _ : IsEmpty (C.NArms g h u) := empty
    simp [hn,Fintype.card_eq_zero]
  · have he := Fintype.card_congr (C.normalArmsEquiv g h u hn)
    change Fintype.card (C.NArms g h u)=P.system.groupArms g h u at he
    rw [P.rawArms_actual] at he
    simpa [hn] using he

abbrev RawSpecialArms (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) :=
  {v:Fin (P.groupSize h)//C.cls h v≠C.cls h u ∧
    (if C.cls h v<C.cls h u then C.color h v else C.color h u)=g}

def groupPair (h:P.Group) (v u:Fin (P.groupSize h)) : P.system.Pair :=
  ⟨(C.mark h v,C.mark h u),congrArg Sigma.fst ((C.groupRead h v).trans (C.groupRead h u).symm)⟩

theorem groupPairDeleted (h:P.Group) (v u:Fin (P.groupSize h))
    (hs:C.special h=true) (ne:C.cls h v≠C.cls h u) :
    C.classData.deleted (C.groupPair h v u)=true := by
  apply decide_eq_true
  change C.classData.special (C.mark h v)=true ∧ C.classData.special (C.mark h u)=true ∧
    P.system.group (C.mark h v)=P.system.group (C.mark h u) ∧ C.classData.cls (C.mark h v)≠C.classData.cls (C.mark h u)
  rw [C.specialRead,C.specialRead,C.groupRead,C.groupRead,C.clsRead,C.clsRead]
  exact ⟨hs,hs,rfl,ne⟩

theorem groupPairDest (h:P.Group) (v u:Fin (P.groupSize h))
    (hs:C.special h=true) (ne:C.cls h v≠C.cls h u) :
    (C.classData.ordered c).dest ⟨C.groupPair h v u,C.groupPairDeleted h v u hs ne⟩=
      if C.cls h v<C.cls h u then C.color h v else C.color h u := by
  have hv : C.classData.special (C.mark h v)=true := (C.specialRead h v).trans hs
  have hu : C.classData.special (C.mark h u)=true := (C.specialRead h u).trans hs
  change (if C.classData.rates.α c (C.mark h v)<C.classData.rates.α c (C.mark h u) then
      C.classData.color (C.mark h v) else C.classData.color (C.mark h u))=_
  rw [(C.classData.specialRates c _ hv).1,(C.classData.specialRates c _ hu).1,
    C.clsRead,C.clsRead,C.colorRead,C.colorRead]

def specialArmsFn (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) (hs:C.special h=true) :
    C.RawSpecialArms g h u→C.SArms (c:=c) g h u := fun v=>
  ⟨⟨C.groupPair h v.val u,C.groupPairDeleted h v.val u hs v.2.1⟩,
    (C.groupPairDest (c:=c) h v.val u hs v.2.1).trans v.2.2,rfl⟩

theorem specialArmsFnInj (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) (hs:C.special h=true) :
    Function.Injective (C.specialArmsFn (c:=c) g h u hs) := by
  intro v w eq
  have e : C.mark h v.val=C.mark h w.val := congrArg
    (fun q:C.SArms (c:=c) g h u=>P.system.l q.val.val) eq
  exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (P.system.groupEquiv.injective e)).2)

theorem specialArmsFnSurj (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) (hs:C.special h=true) :
    Function.Surjective (C.specialArmsFn (c:=c) g h u hs) := by
  rintro ⟨⟨q,hq⟩,hd,he⟩
  have read := C.classData.deletedRead q hq
  obtain ⟨⟨h',v⟩,hv⟩ := P.system.groupEquiv.surjective (P.system.l q)
  have hmark : C.mark h' v=P.system.l q := hv
  have hh : h'=h := (C.groupRead h' v).symm.trans
    ((congrArg P.system.group hmark).trans (read.2.2.1.trans
      ((congrArg P.system.group he).trans (C.groupRead h u))))
  subst h'
  have eq : C.groupPair h v u=q := Subtype.ext (Prod.ext hmark he.symm)
  have ne : C.cls h v≠C.cls h u := by
    have e := read.2.2.2
    rw [←hmark,he,C.clsRead,C.clsRead] at e
    exact e
  have dest : (if C.cls h v<C.cls h u then C.color h v else C.color h u)=g := by
    rw [←C.groupPairDest (c:=c) h v u hs ne]
    exact (congrArg ((C.classData.ordered c).dest) (Subtype.ext eq)).trans hd
  exact ⟨⟨v,ne,dest⟩,Subtype.ext (Subtype.ext eq)⟩

theorem specialArmsCount (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) :
    Fintype.card (C.SArms (c:=c) g h u)=C.specialArms g h u := by
  cases hs:C.special h
  · have empty : IsEmpty (C.SArms (c:=c) g h u) := ⟨fun p=>by
      have htrue := (C.classData.deletedRead p.val.val p.val.2).2.1
      have he : P.system.u p.val.val=C.mark h u := p.2.2
      rw [he,C.specialRead h u,hs] at htrue
      contradiction⟩
    let _ : IsEmpty (C.SArms (c:=c) g h u) := empty
    simp [specialArms,hs,Fintype.card_eq_zero]
  · let e := Equiv.ofBijective (C.specialArmsFn (c:=c) g h u hs)
        ⟨C.specialArmsFnInj (c:=c) g h u hs,C.specialArmsFnSurj (c:=c) g h u hs⟩
    simpa [specialArms,hs] using (Fintype.card_congr e).symm

/-- Actual hybrid row count = exact literal raw integer normal/special
operand counts. The bijections above retain every true physical eval
and source mark, rather than equating two unrelated dimensions. -/
theorem rawArmsActual (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) :
    C.groupLabels.arms (c:=c) g h u=C.rawArms g h u := by
  let eq := sumSubtypeEquiv2039 (fun p:C.classData.HybridIndex (c:=c)=>
    C.classData.hybridDest p=g ∧ C.classData.hybridEval p=C.mark h u)
  have hcard := Fintype.card_congr eq
  change C.groupLabels.arms (c:=c) g h u=Fintype.card (C.NArms g h u⊕C.SArms (c:=c) g h u) at hcard
  rw [hcard,Fintype.card_sum,C.normalArmsCount,C.specialArmsCount]
  rfl

#print axioms normalArmsCount
#print axioms specialArmsCount
#print axioms rawArmsActual
end
end RawOwnerPlan2039.RawClasses
end RectangularH3.FA2039S
