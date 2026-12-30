import FAV24ReceiverPackingDataV102039

open scoped BigOperators
namespace RectangularH3.FA2039S
namespace OwnerSystem2039
variable {a b r : ℕ} {D : OwnerSystem2039 a b r}
noncomputable section
namespace ReceiverPacking
variable {c : ℕ} {g : Fin a} (A : D.ReceiverPacking c g)

def load (pi : Fin A.num→Equiv.Perm (Fin A.ell)) (s : Fin A.ell) : ℕ :=
  ∑i,A.padded i (pi i s)

structure Balanced where
  pi : Fin A.num→Equiv.Perm (Fin A.ell)
  cap : ∀s,A.load pi s≤A.K
  fill : (Σs:Fin A.ell,Fin (A.K-A.load pi s))↪A.Outside
  apart : ∀j i,fill j≠A.pin i

def chooseBalanced : A.Balanced := by
  let pi := Classical.choose A.balanced
  have spec := Classical.choose_spec A.balanced
  let fill := Classical.choose spec.2
  exact ⟨pi,spec.1,fill,Classical.choose_spec spec.2⟩

namespace Balanced
variable {A} (B : A.Balanced)
abbrev Filler := Σs:Fin A.ell,Fin (A.K-A.load B.pi s)
abbrev Placed := A.Reserved⊕B.Filler

def outsidePlaced : B.Placed↪A.Outside :=
  combinedPlaced2039 A.pin B.fill B.apart

def placed : B.Placed↪Fin r :=
  B.outsidePlaced.trans ⟨Subtype.val,Subtype.val_injective⟩

def seat : B.Placed→Fin A.ell :=
  Sum.elim (fun x=>(B.pi x.1).symm (A.embed x.1 x.2)) Sigma.fst

def reserved : B.Placed→Bool := Sum.elim (fun _=>true) (fun _=>false)

theorem placedReserve (x : A.Reserved) : B.placed (.inl x)=A.mark x := rfl
theorem placedFill (x : B.Filler) : B.placed (.inr x)=(B.fill x).val := rfl

theorem allSent (p : D.Transfer) (h : D.dest p=g) :
    ∃x:B.Placed,B.reserved x=true ∧ B.placed x=p.1 := by
  obtain ⟨x,hx⟩ := A.coversActive p.1 (A.allSent p h)
  exact ⟨.inl x,rfl,hx⟩

theorem oneEval (x y : B.Placed) (hx : B.reserved x=true) (hy : B.reserved y=true)
    (hg : D.group (B.placed x)=D.group (B.placed y))
    (hs : B.seat x=B.seat y) : x=y := by
  rcases x with x|x <;> rcases y with y|y
  · rcases x with ⟨i,u⟩
    rcases y with ⟨j,v⟩
    rw [B.placedReserve,B.placedReserve,A.mark_group,A.mark_group] at hg
    have ij : i=j := A.groupAt.injective (Subtype.ext hg)
    subst j
    have he : A.embed i u=A.embed i v := (B.pi i).symm.injective hs
    exact congrArg Sum.inl (congrArg (Sigma.mk i) ((A.embed i).injective he))
  · contradiction
  · contradiction
  · contradiction

theorem reservedVsFiller (x y : B.Placed) (hx : B.reserved x=true) (hy : B.reserved y=false) :
    D.group (B.placed x)≠D.group (B.placed y) := by
  rcases x with x|x <;> rcases y with y|y
  · contradiction
  · intro hg
    rw [B.placedReserve,B.placedFill] at hg
    have hactive : A.active (D.group (B.fill y).val)=true := by
      rw [←hg]
      exact A.group_active x
    obtain ⟨z,hz⟩ := A.coversActive (B.fill y).val hactive
    exact B.apart y z (Subtype.ext hz.symm)
  · contradiction
  · contradiction

def U : D.PlacedReceiver g A.ell B.Placed where
  placed:=B.placed
  seat:=B.seat
  reserved:=B.reserved
  allSent:=B.allSent
  oneEvalPerGroupSeat:=B.oneEval
  reservedVsFiller:=B.reservedVsFiller

theorem outside (x : B.Placed) :
    D.owner (B.U.placed x)≠g ∧ D.owner (B.U.placed x)≠(A.seq 0).val :=
  (B.outsidePlaced x).2

theorem reserveWeight (x : A.Reserved) :
    B.U.weight (.inl x)=A.weight x.1 x.2 := rfl

theorem fillerNoArm (x : B.Filler) : IsEmpty (B.U.ArmsAt (.inr x)) := by
  refine ⟨fun w=>?_⟩
  have h := B.U.armReserved (.inr x) w
  change false=true at h
  exact Bool.noConfusion h

theorem fillerWeight (x : B.Filler) : B.U.weight (.inr x)=1 := by
  let _ : IsEmpty (B.U.ArmsAt (.inr x)) := B.fillerNoArm x
  unfold PlacedReceiver.weight
  rw [Fintype.card_eq_zero]
  rfl

theorem weightEq (x : B.Placed) :
    B.U.weight x=Sum.elim (fun z=>A.weight z.1 z.2) (fun _=>1) x := by
  rcases x with x|x
  · exact B.reserveWeight x
  · exact B.fillerWeight x

theorem mass (s : Fin A.ell) :
    ∑x:B.U.SeatMarks s,B.U.weight x.val=A.K := by
  classical
  calc
    _ = ∑x:B.U.SeatMarks s,Sum.elim (fun z=>A.weight z.1 z.2) (fun _=>1) x.val := by
      apply Finset.sum_congr rfl
      intro x _
      exact B.weightEq x.val
    _ = _ := combinedSeatMass2039 A.len A.embed B.pi A.weight
      (A.load B.pi) (fun _=>rfl) B.cap s

def toPaid : D.PaidReceiverPlan c g B.Placed where
  t:=A.t
  seq:=A.seq
  predecessor:=A.predecessor
  nextOnPath:=A.nextOnPath
  fixedBound:=A.fixedBound
  ngb:=A.ngb
  sizes:=A.sizes
  U:=B.U
  outside:=B.outside
  mass:=B.mass

end Balanced
end ReceiverPacking

/-- Uniform V24 ordinary packet proof. Every receiver requires only
literal native/signed integer packet packing inequalities, owner/path
data and actual finite label partition. All permutations, outside fills,
row counts, private pivots, complex cofactor matrices and rank witnesses
are constructed by the preceding proofs, not supplied as hypotheses. -/
theorem grid_of_receiver_packings (c : ℕ) (A : ∀g,D.ReceiverPacking c g) :
    GridSpan a b c r :=
  D.grid_of_paid_receivers c
    (I:=fun g=>(A g).chooseBalanced.Placed)
    (fun g=>(A g).chooseBalanced.toPaid)

end
end OwnerSystem2039
#print axioms OwnerSystem2039.ReceiverPacking.Balanced.mass
#print axioms OwnerSystem2039.ReceiverPacking.Balanced.toPaid
#print axioms OwnerSystem2039.grid_of_receiver_packings
end RectangularH3.FA2039S
