import FAV24SpecialClassPaidGrid2039
import FAV24ReceiverPackingDataV102039

open scoped BigOperators
namespace RectangularH3.FA2039S
namespace SpecialClassData2039
noncomputable section
variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
variable {D : OwnerSystem2039 a b r} (C : SpecialClassData2039 D H)

/-- A true refined group equivalence. Dummy initialization groups may
have been split, but labels are the SAME original owner marks. -/
structure GroupLabels where
  len : H→ℕ
  mark : (Σh:H,Fin (len h))≃Fin r
  groupRead : ∀h u,C.group (mark ⟨h,u⟩)=h

namespace GroupLabels
variable {C} (G : C.GroupLabels)
theorem inverseGroup (u : Fin r) : (G.mark.symm u).1=C.group u := by
  have h:=G.groupRead (G.mark.symm u).1 (G.mark.symm u).2
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Both normal cofactors and true special deleted pairs contribute one
unit of actual arm count. This is the exact original label count, not
a free row budget. -/
def arms (g:Fin a) (h:H) (u:Fin (G.len h)) : ℕ :=
  Fintype.card {p:C.HybridIndex (c:=c)//C.hybridDest p=g ∧ C.hybridEval p=G.mark ⟨h,u⟩}
def weight (g:Fin a) (h:H) (u:Fin (G.len h)) : ℕ := 1+G.arms (c:=c) g h u
end GroupLabels

/-- Exact general class-packet integer packing gate, supporting direct
padded permutations or conservative balanced packing, and using only
an outside subset (so signed slack is allowed). -/
structure ClassPacking (G : C.GroupLabels) (g : Fin a) where
  t : ℕ
  seq : Fin (t+1)≃{i:Fin a//i≠g}
  predecessor : D.next (seq 0).val=g
  nextOnPath : ∀i:Fin t,D.next (seq i.succ).val=(seq i.castSucc).val
  fixedBound : D.M g+D.M (seq 0).val≤c
  ngb : D.M g≤b
  sizes : ∀i,b-D.M g≤D.M (seq i).val ∧ D.M (seq i).val≤b
  active : H→Bool
  groupAway : ∀h:{h:H//active h=true},∀u,D.owner (G.mark ⟨h.val,u⟩)≠g ∧
    D.owner (G.mark ⟨h.val,u⟩)≠(seq 0).val
  allSent : ∀p:C.HybridIndex (c:=c),C.hybridDest p=g→active (C.group (C.hybridEval p))=true
  fit : ∀h:{h:H//active h=true},G.len h.val≤c-(D.M g+D.M (seq 0).val)
  maxArm : ℕ
  weightCap : ∀h:{h:H//active h=true},∀u,G.arms (c:=c) g h.val u≤maxArm
  paid : ((∑h:{h:H//active h=true},∑u,G.weight (c:=c) g h.val u)+
    (c-(D.M g+D.M (seq 0).val)-1)*maxArm≤
      (b-D.M g)*(c-(D.M g+D.M (seq 0).val))) ∨
    ∃pi : {h:H//active h=true} → Equiv.Perm (Fin (c-(D.M g+D.M (seq 0).val))),
      ∀s,(∑h:{h:H//active h=true},
        paddedWeight2039 (Fin.castLEEmb (fit h))
          (G.weight (c:=c) g h.val) (pi h s))≤b-D.M g
  enough : (b-D.M g)*(c-(D.M g+D.M (seq 0).val))≤
    Fintype.card (D.OutsideMark g (seq 0).val)+
      ∑h:{h:H//active h=true},∑u,G.arms (c:=c) g h.val u

namespace ClassPacking
variable {C} {G : C.GroupLabels} {g : Fin a} (A : C.ClassPacking (c:=c) G g)
abbrev ell := c-(D.M g+D.M (A.seq 0).val)
abbrev K (_A : C.ClassPacking (c:=c) G g) := b-D.M g
abbrev Outside := D.OutsideMark g (A.seq 0).val
abbrev Active := {h:H//A.active h=true}
abbrev num := Fintype.card A.Active
def groupAt : Fin A.num≃A.Active := (Fintype.equivFin A.Active).symm
def len (i : Fin A.num) := G.len (A.groupAt i).val
abbrev Reserved := Σi:Fin A.num,Fin (A.len i)
def groupIndex (x : A.Reserved) : H := (A.groupAt x.1).val
def mark (x : A.Reserved) : Fin r := G.mark ⟨A.groupIndex x,x.2⟩

theorem mark_group (x:A.Reserved) : C.group (A.mark x)=A.groupIndex x := G.groupRead _ _
theorem group_active (x:A.Reserved) : A.active (C.group (A.mark x))=true := by
  rw [A.mark_group]
  exact (A.groupAt x.1).2

theorem mark_inj : Function.Injective A.mark := by
  intro x y h
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  have he := G.mark.injective h
  have ij : i=j := A.groupAt.injective (Subtype.ext (Sigma.mk.inj_iff.mp he).1)
  subst j
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

theorem coversActive (u : Fin r) (hu : A.active (C.group u)=true) :
    ∃x:A.Reserved,A.mark x=u := by
  let i:=A.groupAt.symm ⟨C.group u,hu⟩
  have eq : (A.groupAt i).val=(G.mark.symm u).1 :=
    (congrArg Subtype.val (A.groupAt.apply_symm_apply ⟨C.group u,hu⟩)).trans (G.inverseGroup u).symm
  let j : Fin (A.len i) := Fin.cast (congrArg G.len eq.symm) (G.mark.symm u).2
  refine ⟨⟨i,j⟩,?_⟩
  have sig_eq {h h' : H} (e:h=h') (v:Fin (G.len h)) :
      (⟨h,v⟩ : Σh:H,Fin (G.len h))=⟨h',Fin.cast (congrArg G.len e) v⟩ := by
    subst h'
    rfl
  have hs : (⟨(A.groupAt i).val,j⟩ : Σh:H,Fin (G.len h))=G.mark.symm u :=
    (sig_eq eq.symm (G.mark.symm u).2).symm
  exact (congrArg G.mark hs).trans (G.mark.apply_symm_apply u)

def pin : A.Reserved↪A.Outside := ⟨fun x=>⟨A.mark x,A.groupAway (A.groupAt x.1) x.2⟩,
  fun x y h=>A.mark_inj (congrArg Subtype.val h)⟩

def embed (i : Fin A.num) : Fin (A.len i)↪Fin A.ell := Fin.castLEEmb (A.fit (A.groupAt i))
def weight (i : Fin A.num) (u : Fin (A.len i)) : ℕ := G.weight (c:=c) g (A.groupAt i).val u
def padded (i : Fin A.num) : Fin A.ell→ℕ := paddedWeight2039 (A.embed i) (A.weight i)
def sent : ℕ := ∑h:A.Active,∑u,G.arms (c:=c) g h.val u

theorem paddedCap (i : Fin A.num) (s : Fin A.ell) : A.padded i s≤A.maxArm+1 := by
  apply paddedWeightBound2039
  intro u
  have h := A.weightCap (A.groupAt i) u
  unfold weight GroupLabels.weight
  omega

theorem spread (i : Fin A.num) (s t : Fin A.ell) : A.padded i s≤A.padded i t+A.maxArm+1 := by
  have h := A.paddedCap i s
  omega

theorem paddedTotal : (∑i,∑s,A.padded i s)=∑h:A.Active,∑u,G.weight (c:=c) g h.val u := by
  calc
    _ = ∑i:Fin A.num,∑u,A.weight i u := by
      apply Finset.sum_congr rfl
      intro i _
      exact paddedWeightTotal2039 (A.embed i) (A.weight i)
    _ = _ := Equiv.sum_comp A.groupAt (fun h=>∑u,G.weight (c:=c) g h.val u)

theorem paidPadded
    (h : (∑h:A.Active,∑u,G.weight (c:=c) g h.val u)+(A.ell-1)*A.maxArm≤A.K*A.ell) :
    (∑i,∑s,A.padded i s)+(A.ell-1)*A.maxArm≤A.K*A.ell := by
  rw [A.paddedTotal]
  exact h

theorem reservedMass : (∑i,∑s,A.padded i s)=Fintype.card A.Reserved+A.sent := by
  rw [A.paddedTotal]
  unfold sent GroupLabels.weight Reserved
  rw [Fintype.card_sigma]
  have eq : (∑h:A.Active,∑u:Fin (G.len h.val),(1+G.arms (c:=c) g h.val u))=
      (∑h:A.Active,G.len h.val)+(∑h:A.Active,∑u,G.arms (c:=c) g h.val u) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_add_distrib]
    simp
  rw [eq]
  congr 1
  calc
    _ = ∑i:Fin A.num,G.len (A.groupAt i).val :=
      (Equiv.sum_comp A.groupAt (fun h=>G.len h.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Fintype.card_fin _).symm

theorem balanced :
    ∃pi:Fin A.num→Equiv.Perm (Fin A.ell),
      let load (s:Fin A.ell) := ∑i,A.padded i (pi i s)
      (∀s,load s≤A.K) ∧
      ∃fill:(Σs:Fin A.ell,Fin (A.K-load s))↪A.Outside,
        ∀j i,fill j≠A.pin i := by
  classical
  rcases A.paid with paid|⟨pi0,hpi0⟩
  · exact actualBalancedPlacement2039 A.pin A.padded A.spread A.reservedMass
      (A.paidPadded paid) A.enough
  · let pi : Fin A.num→Equiv.Perm (Fin A.ell) := fun i=>pi0 (A.groupAt i)
    let load (s:Fin A.ell) := ∑i,A.padded i (pi i s)
    have cap : ∀s,load s≤A.K := by
      intro s
      unfold load
      have h := Equiv.sum_comp A.groupAt
        (fun h:A.Active=>paddedWeight2039 (Fin.castLEEmb (A.fit h))
          (G.weight (c:=c) g h.val) (pi0 h s))
      change (∑i,A.padded i (pi i s))=_ at h
      rw [h]
      exact hpi0 s
    have mass : (∑s,load s)=Fintype.card A.Reserved+A.sent := by
      unfold load
      rw [Finset.sum_comm,←A.reservedMass]
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp (pi i) (A.padded i)
    exact ⟨pi,cap,fillActualOutsideSeats2039 A.pin load cap mass A.enough⟩

#print axioms coversActive
#print axioms reservedMass
#print axioms balanced
end ClassPacking
end
end SpecialClassData2039
end RectangularH3.FA2039S
