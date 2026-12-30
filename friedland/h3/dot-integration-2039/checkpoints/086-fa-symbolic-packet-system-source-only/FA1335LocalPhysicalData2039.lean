import FA1335PhysicalOwnerChecks2039
import FAFullPacket1335Labels
namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M d ownerLabel)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def evalEData : Array (Array Nat) := #[#[0,3,4,5,6,1,2],#[1,3,4,5,6,0,2],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,3,4,5,6,7,1,2],#[1,3,4,5,6,7,0,2],#[2,3,4,5,6,7,0,1],#[0,1,2,3,6,7,4,5],#[0,1,2,4,6,7,3,5],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,4,5,7,6,3],#[0,3,4,5,6,1,2],#[1,3,4,5,6,0,2],#[2,3,4,5,6,0,1],#[0,1,2,3,6,4,5],#[0,1,2,4,6,3,5],#[0,1,2,5,6,3,4],#[0,1,2,5,6,3,4],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[2,3,4,6,7,5,0,1],#[1,2,3,4,7,5,6,0],#[0,3,4,5,6,7,1,2],#[1,3,4,5,6,7,0,2],#[2,3,4,5,6,7,0,1],#[0,1,2,3,6,7,4,5],#[0,1,2,4,6,7,3,5],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,4,5,7,6,3],#[0,3,4,5,6,1,2],#[1,3,4,5,6,0,2],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[0,1,2,3,4,5,6],#[0,1,2,3,5,4,6],#[0,1,2,3,6,4,5],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[2,3,4,6,7,5,0,1],#[1,2,3,4,7,5,6,0],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,3,4,5,6,7,1,2],#[1,3,4,5,6,7,0,2],#[2,3,4,5,6,7,0,1],#[0,1,2,3,6,7,4,5],#[0,1,2,4,6,7,3,5],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,4,5,7,6,3]]
def evalInvData : Array (Array Nat) := #[#[0,5,6,1,2,3,4],#[5,0,6,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,6,7,1,2,3,4,5],#[6,0,7,1,2,3,4,5],#[6,7,0,1,2,3,4,5],#[0,1,2,3,6,7,4,5],#[0,1,2,6,3,7,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,7,3,4,6,5],#[0,5,6,1,2,3,4],#[5,0,6,1,2,3,4],#[5,6,0,1,2,3,4],#[0,1,2,3,5,6,4],#[0,1,2,5,3,6,4],#[0,1,2,5,6,3,4],#[0,1,2,5,6,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[6,7,0,1,2,5,3,4],#[7,0,1,2,3,5,6,4],#[0,6,7,1,2,3,4,5],#[6,0,7,1,2,3,4,5],#[6,7,0,1,2,3,4,5],#[0,1,2,3,6,7,4,5],#[0,1,2,6,3,7,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,7,3,4,6,5],#[0,5,6,1,2,3,4],#[5,0,6,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[0,1,2,3,4,5,6],#[0,1,2,3,5,4,6],#[0,1,2,3,5,6,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[6,7,0,1,2,5,3,4],#[7,0,1,2,3,5,6,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,6,7,1,2,3,4,5],#[6,0,7,1,2,3,4,5],#[6,7,0,1,2,3,4,5],#[0,1,2,3,6,7,4,5],#[0,1,2,6,3,7,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,7,3,4,6,5]]

def physOwner (p : Fin ntr) : Fin a := owner (evalMark p)
def evalM (u : Fin r) : ℕ := M (owner u)
def evalK (u : Fin r) : ℕ := b-M (next (owner u))
def evalD (u : Fin r) : ℕ := d (owner u)
def evalS (u : Fin r) : ℕ := M (next (owner u))
def localEData (p : Fin ntr) : Array Nat := evalEData[(evalMark p).val]!
def localInvData (p : Fin ntr) : Array Nat := evalInvData[(evalMark p).val]!
def pm (p : Fin ntr) : ℕ := evalM (evalMark p)
def pk (p : Fin ntr) : ℕ := evalK (evalMark p)
def pd (p : Fin ntr) : ℕ := evalD (evalMark p)
def ps (p : Fin ntr) : ℕ := evalS (evalMark p)
theorem evalSizeSplit : ∀u:Fin r,evalK u+evalD u=evalM u := by decide +kernel
theorem sizeSplit : ∀p:Fin ntr,pk p+pd p=pm p := fun p=>evalSizeSplit (evalMark p)
theorem evalBasisSplit : ∀u:Fin r,evalK u+evalS u=b := by decide +kernel
theorem basisSplit : ∀p:Fin ntr,pk p+ps p=b := fun p=>evalBasisSplit (evalMark p)
theorem srcCountCorrect : ∀p:Fin ntr,srcCount p=pk p := by decide +kernel
theorem localOwnerCorrect : ∀i:Fin a,∀j:Fin (M i),owner (ownerLabel ⟨i,j⟩)=i := by decide +kernel
def mark (p : Fin ntr) (i : Fin (pm p)) : Fin r := ownerLabel ⟨physOwner p,i⟩
def markNext (p : Fin ntr) (i : Fin (ps p)) : Fin r := ownerLabel ⟨next (physOwner p),i⟩
def localPairFn (p : Fin ntr) (i : Fin (pm p)) : Pair :=
  ⟨(mark p i,evalMark p),localOwnerCorrect (physOwner p) i⟩
theorem localPair_inj (p : Fin ntr) : Function.Injective (localPairFn p) := by
  intro i j h
  have h' := congrArg (fun q:Pair=>q.val.1) h
  change ownerLabel ⟨physOwner p,i⟩=ownerLabel ⟨physOwner p,j⟩ at h'
  have eq := ownerLabel.injective h'
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2
def localPair (p : Fin ntr) : Fin (pm p)↪Pair := ⟨localPairFn p,localPair_inj p⟩
def evalRaw (u : Fin r) (i : Fin (evalK u+evalD u)) : ℕ := evalEData[u.val]![i.val]!
def evalInvRaw (u : Fin r) (i : Fin (evalM u)) : ℕ := evalInvData[u.val]![i.val]!
theorem evalRawBound : ∀u i,evalRaw u i<evalM u := by decide +kernel
theorem evalInvBound : ∀u i,evalInvRaw u i<evalK u+evalD u := by decide +kernel
def evalFwd (u : Fin r) (i : Fin (evalK u+evalD u)) : Fin (evalM u) := ⟨evalRaw u i,evalRawBound u i⟩
def evalInv (u : Fin r) (i : Fin (evalM u)) : Fin (evalK u+evalD u) := ⟨evalInvRaw u i,evalInvBound u i⟩
theorem evalLeft : ∀u i,evalInv u (evalFwd u i)=i := by decide +kernel
theorem evalRight : ∀u i,evalFwd u (evalInv u i)=i := by decide +kernel
def localFwd (p : Fin ntr) (i : Fin (pk p+pd p)) : Fin (pm p) := evalFwd (evalMark p) i
def localInv (p : Fin ntr) (i : Fin (pm p)) : Fin (pk p+pd p) := evalInv (evalMark p) i
theorem localLeft : ∀p i,localInv p (localFwd p i)=i := fun p=>evalLeft (evalMark p)
theorem localRight : ∀p i,localFwd p (localInv p i)=i := fun p=>evalRight (evalMark p)
def localEquiv (p : Fin ntr) : Fin (pk p)⊕Fin (pd p)≃Fin (pm p) :=
  finSumFinEquiv.trans ⟨localFwd p,localInv p,localLeft p,localRight p⟩
theorem selBound : ∀p:Fin ntr,sel p<pd p := by decide +kernel
def localSel (p : Fin ntr) : Fin (pd p) := ⟨sel p,selBound p⟩
theorem actualSelLabel : ∀p:Fin ntr,mark p (localEquiv p (.inr (localSel p)))=source p := by decide +kernel
def basisEquiv (p : Fin ntr) : Fin b≃Fin (pk p)⊕Fin (ps p) :=
  (finCongr (basisSplit p).symm).trans finSumFinEquiv.symm
theorem actualBasisLabel : ∀p z,basis p z=
  Sum.elim (fun j=>mark p (localEquiv p (.inl j))) (markNext p) (basisEquiv p z) := by decide +kernel
theorem basisEquivValue (p : Fin ntr) (z : Fin b) :
    (finSumFinEquiv (basisEquiv p z)).val=z.val := by
  have h := finSumFinEquiv.apply_symm_apply (Fin.cast (basisSplit p).symm z)
  exact congrArg Fin.val h
theorem srcBasisInl : ∀p z,src p z=true→∃j,basisEquiv p z=.inl j := by
  intro p z h
  change decide (z.val<srcCount p)=true at h
  have hb : z.val<pk p := by rw [←srcCountCorrect p];exact of_decide_eq_true h
  cases he:basisEquiv p z with
  | inl j => exact ⟨j,he⟩
  | inr j =>
    have he' := basisEquivValue p z
    rw [he] at he'
    change pk p+j.val=z.val at he'
    omega
theorem srcBasisInr : ∀p z,src p z=false→∃j,basisEquiv p z=.inr j := by
  intro p z h
  change decide (z.val<srcCount p)=false at h
  have hb : ¬z.val<pk p := by rw [←srcCountCorrect p];exact of_decide_eq_false h
  cases he:basisEquiv p z with
  | inl j =>
    have he' := basisEquivValue p z
    rw [he] at he'
    change j.val=z.val at he'
    exact False.elim (hb (he' ▸ j.isLt))
  | inr j => exact ⟨j,he⟩
theorem localSelPair (p : Fin ntr) : localPair p (localEquiv p (.inr (localSel p)))=q0 p := by
  apply Subtype.ext
  change (mark p (localEquiv p (.inr (localSel p))),evalMark p)=(source p,evalMark p)
  rw [actualSelLabel]
theorem localBasisPair (p : Fin ntr) (z : Fin b) (h : src p z=true) :
    ∃j:Fin (pk p),qs p z=localPair p (localEquiv p (.inl j)) := by
  obtain ⟨j,hj⟩ := srcBasisInl p z h
  refine ⟨j,?_⟩
  apply Subtype.ext
  simp only [qs,h,dif_pos]
  change (basis p z,evalMark p)=_
  rw [actualBasisLabel p z,hj]
  rfl
theorem localSupport (p : Fin ntr) (q : Pair) (h : cofactorIndexSupport2039 src q0 qs q p) :
    q∈Set.range (localPair p) := by
  rcases h with h|⟨z,hz,h⟩
  · exact ⟨localEquiv p (.inr (localSel p)),(localSelPair p).trans h.symm⟩
  · obtain ⟨j,hj⟩ := localBasisPair p z hz
    exact ⟨localEquiv p (.inl j),hj.symm.trans h.symm⟩

theorem localComplementDisjoint (p : Fin ntr) (z : Fin b) (h : src p z=true)
    (j : Fin (pd p)) : localPair p (localEquiv p (.inr j))≠qs p z := by
  obtain ⟨i,eq⟩ := localBasisPair p z h
  intro h'
  rw [eq] at h'
  exact Sum.noConfusion ((localEquiv p).injective ((localPair p).injective h'))

#print axioms sizeSplit
#print axioms localPair_inj
#print axioms localLeft
#print axioms localRight
#print axioms actualSelLabel
#print axioms actualBasisLabel
#print axioms localBasisPair
#print axioms localSupport
#print axioms localComplementDisjoint
end RectangularH3.FAActual13352039
