import FAV24SpecialRawArmFormula2039

open scoped BigOperators
namespace RectangularH3.FA2039S
namespace RawOwnerPlan2039.RawClasses
variable {a b r : ℕ} {P : RawOwnerPlan2039 a b r} (C : P.RawClasses)

/-- Raw owner coordinates, before the noncomputable physical label
equivalence. Every owner mark is present once, even in dummy groups. -/
abbrev OwnerCoord (i:Fin a) := Σg:Fin (P.ng i),Fin (P.k i g+P.q i g)

def rawKeep (i:Fin a) (x y:C.OwnerCoord i) : Bool :=
  !(decide (C.special ⟨i,x.1⟩=true ∧ C.special ⟨i,y.1⟩=true ∧
    x.1=y.1 ∧ C.cls ⟨i,x.1⟩ x.2≠C.cls ⟨i,y.1⟩ y.2))
def rawKeepCount (i:Fin a) (y:C.OwnerCoord i) : ℕ :=
  Fintype.card {x:C.OwnerCoord i//C.rawKeep i x y=true}
def rawShortage (i:Fin a) : ℕ :=
  ∑y:C.OwnerCoord i,(b-P.M (nextOwner2039 i))-C.rawKeepCount i y

def roomOK (c:ℕ) : Prop := ∀i:Fin a,
  P.M (nextOwner2039 i)+P.M i≤c ∧
  b-P.M (nextOwner2039 i)≤P.M i ∧
  P.M (nextOwner2039 i)+P.M i+C.rawShortage i+
    (c-(P.M (nextOwner2039 i)+P.M i))*(b-P.M (nextOwner2039 i))≤r
instance (c:ℕ) : Decidable (C.roomOK c) := by unfold roomOK;infer_instance

noncomputable section
/-- Literal true retained-pair flag equals its raw coordinate comparison. -/
theorem keepRead (i:Fin a) (x y:C.OwnerCoord i) :
    C.classData.keep i (P.packetCoords i x) (P.packetCoords i y)=C.rawKeep i x y := by
  rcases x with ⟨g,u⟩
  rcases y with ⟨h,v⟩
  change !(decide (C.classData.special (C.mark ⟨i,g⟩ u)=true ∧
      C.classData.special (C.mark ⟨i,h⟩ v)=true ∧
      P.system.group (C.mark ⟨i,g⟩ u)=P.system.group (C.mark ⟨i,h⟩ v) ∧
      C.classData.cls (C.mark ⟨i,g⟩ u)≠C.classData.cls (C.mark ⟨i,h⟩ v)))=_
  rw [C.specialRead,C.specialRead,C.groupRead,C.groupRead,C.clsRead,C.clsRead]
  unfold rawKeep
  have eq : ((⟨i,g⟩ : P.Group)=⟨i,h⟩) ↔ g=h := by
    constructor
    · intro e
      exact eq_of_heq (Sigma.mk.inj_iff.mp e).2
    · intro e
      subst h
      rfl
  simp only [eq]

def keepEquiv (i:Fin a) (y:C.OwnerCoord i) :
    {x:C.OwnerCoord i//C.rawKeep i x y=true}≃
      {x:Fin (P.M i)//C.classData.keep i x (P.packetCoords i y)=true} := by
  refine ⟨fun x=>⟨P.packetCoords i x.val,(C.keepRead i x.val y).trans x.2⟩,
    fun x=>⟨(P.packetCoords i).symm x.val,?_⟩,?_,?_⟩
  · rw [←C.keepRead i ((P.packetCoords i).symm x.val) y,Equiv.apply_symm_apply]
    exact x.2
  · intro x
    exact Subtype.ext ((P.packetCoords i).symm_apply_apply x.val)
  · intro x
    exact Subtype.ext ((P.packetCoords i).apply_symm_apply x.val)

theorem keepCountRead (i:Fin a) (y:C.OwnerCoord i) :
    C.rawKeepCount i y=Fintype.card {x:Fin (P.M i)//C.classData.keep i x (P.packetCoords i y)=true} :=
  Fintype.card_congr (C.keepEquiv i y)

theorem shortageRead (i:Fin a) : C.rawShortage i=
    ∑y:Fin (P.M i),(b-P.M (nextOwner2039 i))-Fintype.card {x:Fin (P.M i)//C.classData.keep i x y=true} := by
  unfold rawShortage
  calc
    _ = ∑y:C.OwnerCoord i,(b-P.M (nextOwner2039 i))-
        Fintype.card {x:Fin (P.M i)//C.classData.keep i x (P.packetCoords i y)=true} := by
      apply Finset.sum_congr rfl
      intro y _
      rw [C.keepCountRead]
    _ = _ := Equiv.sum_comp (P.packetCoords i) _

def retainedRoom (c:ℕ) (ok:C.roomOK c) : C.classData.RetainedRoom (c:=c) :=
  ⟨P.ownerBound,(fun i=>(ok i).1),(fun i=>(ok i).2.1),fun i=>by
    change P.M (nextOwner2039 i)+P.M i+
      (∑y:Fin (P.M i),(b-P.M (nextOwner2039 i))-Fintype.card {x:Fin (P.M i)//C.classData.keep i x y=true})+
      (c-(P.M (nextOwner2039 i)+P.M i))*(b-P.M (nextOwner2039 i))≤r
    rw [←C.shortageRead]
    exact (ok i).2.2⟩

#print axioms keepRead
#print axioms keepCountRead
#print axioms retainedRoom
end
end RawOwnerPlan2039.RawClasses
end RectangularH3.FA2039S
