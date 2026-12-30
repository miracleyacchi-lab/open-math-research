import FAV24PaidReceiverPlanV82039
import FAV24PaddedSeatMass2039

open scoped BigOperators
namespace RectangularH3.FA2039S
namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

abbrev OutsideMark (g prev : Fin a) := {u:Fin r//D.owner u≠g ∧ D.owner u≠prev}

def groupArms (g : Fin a) (h : D.Group) (u : Fin (D.groupSize h)) : ℕ :=
  Fintype.card {w:Fin (D.d (D.owner (D.flattenGroup ⟨h,u⟩)))//
    D.dest ⟨D.flattenGroup ⟨h,u⟩,w⟩=g}

def groupWeight (g : Fin a) (h : D.Group) (u : Fin (D.groupSize h)) : ℕ :=
  1+D.groupArms g h u

abbrev ActivePacket (active : D.Group → Bool) := {h:D.Group//active h=true}

/-- The exact arithmetic ordinary-packet gate (including signed X<0).
Every field is determined by integer owner/packet lengths, destinations
and bitmasks, or true finite group bijections. No actual seat permutation,
row order, cofactor or rank is supplied. -/
structure ReceiverPacking (c : ℕ) (g : Fin a) where
  t : ℕ
  seq : Fin (t+1)≃{i:Fin a//i≠g}
  predecessor : D.next (seq 0).val=g
  nextOnPath : ∀i:Fin t,D.next (seq i.succ).val=(seq i.castSucc).val
  fixedBound : D.M g+D.M (seq 0).val≤c
  ngb : D.M g≤b
  sizes : ∀i,b-D.M g≤D.M (seq i).val ∧ D.M (seq i).val≤b
  active : D.Group → Bool
  groupAway : ∀h:D.ActivePacket active,h.val.1≠g ∧ h.val.1≠(seq 0).val
  allSent : ∀p:D.Transfer,D.dest p=g → active (D.group p.1)=true
  fit : ∀h:D.ActivePacket active,D.groupSize h.val≤c-(D.M g+D.M (seq 0).val)
  maxArm : ℕ
  weightCap : ∀h:D.ActivePacket active,∀u,D.groupArms g h.val u≤maxArm
  paid : ((∑h:D.ActivePacket active,∑u,D.groupWeight g h.val u)+
    (c-(D.M g+D.M (seq 0).val)-1)*maxArm≤
      (b-D.M g)*(c-(D.M g+D.M (seq 0).val))) ∨
    ∃pi : D.ActivePacket active → Equiv.Perm (Fin (c-(D.M g+D.M (seq 0).val))),
      ∀s,(∑h:D.ActivePacket active,
        paddedWeight2039 (Fin.castLEEmb (fit h))
          (D.groupWeight g h.val) (pi h s))≤b-D.M g
  enough : (b-D.M g)*(c-(D.M g+D.M (seq 0).val))≤
    Fintype.card (D.OutsideMark g (seq 0).val)+
      ∑h:D.ActivePacket active,∑u,D.groupArms g h.val u

namespace ReceiverPacking
variable {D} {c : ℕ} {g : Fin a} (A : D.ReceiverPacking c g)
abbrev ell := c-(D.M g+D.M (A.seq 0).val)
abbrev K (_A : D.ReceiverPacking c g) : ℕ := b-D.M g
abbrev Outside := D.OutsideMark g (A.seq 0).val
abbrev Active := D.ActivePacket A.active
abbrev num := Fintype.card A.Active
def groupAt : Fin A.num≃A.Active := (Fintype.equivFin A.Active).symm
def len (i : Fin A.num) := D.groupSize (A.groupAt i).val
abbrev Reserved := Σi:Fin A.num,Fin (A.len i)

def groupIndex (x : A.Reserved) : D.Group := (A.groupAt x.1).val
def mark (x : A.Reserved) : Fin r := D.flattenGroup ⟨A.groupIndex x,x.2⟩

theorem mark_group (x : A.Reserved) : D.group (A.mark x)=A.groupIndex x :=
  congrArg Sigma.fst (D.flattened_left ⟨A.groupIndex x,x.2⟩)

theorem group_active (x : A.Reserved) : A.active (D.group (A.mark x))=true := by
  rw [A.mark_group]
  exact (A.groupAt x.1).2

theorem mark_owner (x : A.Reserved) : D.owner (A.mark x)=(A.groupIndex x).1 :=
  congrArg Sigma.fst (A.mark_group x)

theorem mark_inj : Function.Injective A.mark := by
  intro x y h
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  have he := D.groupEquiv.injective h
  have ij : i=j := A.groupAt.injective (Subtype.ext (Sigma.mk.inj_iff.mp he).1)
  subst j
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

theorem coversActive (u : Fin r) (hu : A.active (D.group u)=true) :
    ∃x:A.Reserved,A.mark x=u := by
  let i := A.groupAt.symm ⟨D.group u,hu⟩
  have eq : (A.groupAt i).val=D.group u := congrArg Subtype.val (A.groupAt.apply_symm_apply ⟨D.group u,hu⟩)
  let j : Fin (A.len i) := Fin.cast (congrArg D.groupSize eq.symm) (D.localPos u)
  refine ⟨⟨i,j⟩,?_⟩
  have sig_eq {h h' : D.Group} (e:h=h') (v:Fin (D.groupSize h)) :
      (⟨h,v⟩ : Σh:D.Group,Fin (D.groupSize h))=⟨h',Fin.cast (congrArg D.groupSize e) v⟩ := by
    subst h'
    rfl
  have hs : (⟨(A.groupAt i).val,j⟩ : Σh:D.Group,Fin (D.groupSize h))=
      D.unflattenGroup u :=
    (sig_eq eq.symm (show Fin (D.groupSize (D.group u)) from D.localPos u)).symm
  exact (congrArg D.flattenGroup hs).trans (D.flattened_right u)

def pin : A.Reserved↪A.Outside where
  toFun x := ⟨A.mark x,by rw [A.mark_owner];exact A.groupAway (A.groupAt x.1)⟩
  inj' := fun x y h=>A.mark_inj (congrArg Subtype.val h)

def embed (i : Fin A.num) : Fin (A.len i)↪Fin A.ell :=
  Fin.castLEEmb (A.fit (A.groupAt i))

def weight (i : Fin A.num) (u : Fin (A.len i)) : ℕ :=
  D.groupWeight g (A.groupAt i).val u

def padded (i : Fin A.num) : Fin A.ell→ℕ :=
  paddedWeight2039 (A.embed i) (A.weight i)

def sent : ℕ := ∑h:A.Active,∑u,D.groupArms g h.val u

theorem paddedCap (i : Fin A.num) (s : Fin A.ell) : A.padded i s≤A.maxArm+1 := by
  apply paddedWeightBound2039
  intro u
  have h := A.weightCap (A.groupAt i) u
  unfold weight groupWeight
  omega

theorem spread (i : Fin A.num) (s t : Fin A.ell) :
    A.padded i s≤A.padded i t+A.maxArm+1 := by
  have h := A.paddedCap i s
  omega

theorem paddedTotal : (∑i,∑s,A.padded i s)=∑h:A.Active,∑u,D.groupWeight g h.val u := by
  calc
    _ = ∑i:Fin A.num,∑u,A.weight i u := by
      apply Finset.sum_congr rfl
      intro i _
      exact paddedWeightTotal2039 (A.embed i) (A.weight i)
    _ = _ := Equiv.sum_comp A.groupAt (fun h=>∑u,D.groupWeight g h.val u)

theorem paidPadded
    (h : (∑h:A.Active,∑u,D.groupWeight g h.val u)+(A.ell-1)*A.maxArm≤A.K*A.ell) :
    (∑i,∑s,A.padded i s)+(A.ell-1)*A.maxArm≤A.K*A.ell := by
  rw [A.paddedTotal]
  exact h

theorem reservedMass : (∑i,∑s,A.padded i s)=Fintype.card A.Reserved+A.sent := by
  rw [A.paddedTotal]
  unfold sent groupWeight Reserved
  rw [Fintype.card_sigma]
  have eq : (∑h:A.Active,∑u:Fin (D.groupSize h.val),(1+D.groupArms g h.val u))=
      (∑h:A.Active,D.groupSize h.val)+(∑h:A.Active,∑u,D.groupArms g h.val u) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_add_distrib]
    simp
  rw [eq]
  congr 1
  calc
    _ = ∑i:Fin A.num,D.groupSize (A.groupAt i).val :=
      (Equiv.sum_comp A.groupAt (fun h=>D.groupSize h.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change D.groupSize (A.groupAt i).val=Fintype.card (Fin (D.groupSize (A.groupAt i).val))
      exact (Fintype.card_fin _).symm

theorem balanced :
    ∃pi:Fin A.num→Equiv.Perm (Fin A.ell),
      let load (s:Fin A.ell) := ∑i,A.padded i (pi i s)
      (∀s,load s≤A.K) ∧
      ∃fill:(Σs:Fin A.ell,Fin (A.K-load s))↪A.Outside,
        ∀j i,fill j≠A.pin i :=
  by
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
            (D.groupWeight g h.val) (pi0 h s))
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

end ReceiverPacking
end
end OwnerSystem2039
#print axioms OwnerSystem2039.ReceiverPacking.coversActive
#print axioms OwnerSystem2039.ReceiverPacking.reservedMass
#print axioms OwnerSystem2039.ReceiverPacking.balanced
end RectangularH3.FA2039S
