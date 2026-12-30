import FAV24SpecialRetainedMinors2039
import FAV24OwnerRawPlanV152039

open scoped BigOperators
namespace RectangularH3.FA2039S
namespace RawOwnerPlan2039
variable {a b r : ℕ} (P : RawOwnerPlan2039 a b r)

/-- Raw ordinary/dummy owner partition plus true ordered special classes.
For this short route each nonnormal group already occupies one initial
dummy group. A separately refined tiny unused residue may be handled by
the more general SpecialClassData2039 route. -/
structure RawClasses where
  normal special : P.Group→Bool
  disjoint : ∀h,special h=true→normal h=false
  cls : ∀h,Fin (P.groupSize h)→ℕ
  color : ∀h,Fin (P.groupSize h)→Fin a
  colorClass : ∀h,u v,special h=true→cls h u=cls h v→color h u=color h v
  colorAway : ∀h,u,special h=true→color h u≠h.1 ∧ color h u≠nextOwner2039 h.1

namespace RawClasses
variable {P} (C : P.RawClasses)
noncomputable section

abbrev D := P.system
/-- All fields read the *existing* true physical label equivalence. -/
def classData : SpecialClassData2039 P.system P.Group where
  normal := fun u=>C.normal (P.system.group u)
  special := fun u=>C.special (P.system.group u)
  group := P.system.group
  refines := fun _ _ h=>h
  normalGroup := fun u v h eq=>⟨(congrArg C.normal eq).trans h,eq⟩
  specialGroup := fun u v h=>congrArg C.special h
  disjoint := fun u=>C.disjoint (P.system.group u)
  cls := fun u=>C.cls (P.system.group u) (P.system.localPos u)
  color := fun u=>C.color (P.system.group u) (P.system.localPos u)
  colorClass := by
    intro u v hu hv hg hc
    let x := P.system.unflattenGroup u
    let y := P.system.unflattenGroup v
    change C.special x.1=true at hu
    change C.special y.1=true at hv
    change x.1=y.1 at hg
    change C.cls x.1 x.2=C.cls y.1 y.2 at hc
    change C.color x.1 x.2=C.color y.1 y.2
    rcases x with ⟨h,i⟩
    rcases y with ⟨h',j⟩
    change h=h' at hg
    subst h'
    exact C.colorClass h i j hu hc
  colorAway := by
    intro u h
    exact C.colorAway (P.system.group u) (P.system.localPos u) h

def groupLabels : C.classData.GroupLabels where
  len:=P.groupSize
  mark:=P.system.groupEquiv
  groupRead:=fun h u=>congrArg Sigma.fst (P.system.flattened_left ⟨h,u⟩)

theorem groupRead (h:P.Group) (u:Fin (P.groupSize h)) :
    P.system.group (P.system.flattenGroup ⟨h,u⟩)=h := C.groupLabels.groupRead h u

theorem normalRead (h:P.Group) (u:Fin (P.groupSize h)) :
    C.classData.normal (P.system.flattenGroup ⟨h,u⟩)=C.normal h :=
  congrArg C.normal (C.groupRead h u)

theorem specialRead (h:P.Group) (u:Fin (P.groupSize h)) :
    C.classData.special (P.system.flattenGroup ⟨h,u⟩)=C.special h :=
  congrArg C.special (C.groupRead h u)

theorem clsRead (h:P.Group) (u:Fin (P.groupSize h)) :
    C.classData.cls (P.system.flattenGroup ⟨h,u⟩)=C.cls h u :=
  congrArg (fun z:Σh:P.Group,Fin (P.groupSize h)=>C.cls z.1 z.2) (P.system.flattened_left ⟨h,u⟩)

theorem colorRead (h:P.Group) (u:Fin (P.groupSize h)) :
    C.classData.color (P.system.flattenGroup ⟨h,u⟩)=C.color h u :=
  congrArg (fun z:Σh:P.Group,Fin (P.groupSize h)=>C.color z.1 z.2) (P.system.flattened_left ⟨h,u⟩)

/-- Raw class count includes exactly the directed source marks for the
particular physical eval and recipient. Earlier class owns the color. -/
def specialArms (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) : ℕ :=
  if C.special h then Fintype.card {v:Fin (P.groupSize h)//C.cls h v≠C.cls h u ∧
    (if C.cls h v<C.cls h u then C.color h v else C.color h u)=g}
  else 0

def rawArms (g:Fin a) (h:P.Group) (u:Fin (P.groupSize h)) : ℕ :=
  (if C.normal h then P.rawArms g h u else 0)+C.specialArms g h u

def active (g:Fin a) (h:P.Group) : Bool := decide (∃u:Fin (P.groupSize h),0<C.rawArms g h u)

#print axioms classData
#print axioms clsRead
#print axioms colorRead
end
end RawClasses
end RawOwnerPlan2039
end RectangularH3.FA2039S
