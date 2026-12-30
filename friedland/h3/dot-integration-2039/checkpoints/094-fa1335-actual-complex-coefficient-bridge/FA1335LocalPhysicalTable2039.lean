import FA1335LocalRawData2039

namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M d ownerLabel)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem evalSizeSplit : ∀u:Fin r,evalK u+evalD u=evalM u := by decide +kernel
theorem sizeSplit : ∀p:Fin ntr,pk p+pd p=pm p := fun p=>evalSizeSplit (evalMark p)
theorem evalBasisSplit : ∀u:Fin r,evalK u+evalS u=b := by decide +kernel
theorem basisSplit : ∀p:Fin ntr,pk p+ps p=b := fun p=>evalBasisSplit (evalMark p)
theorem srcCountCorrect : ∀p:Fin ntr,srcCount p=pk p := by decide +kernel
theorem localOwnerCorrect : ∀i:Fin a,∀j:Fin (M i),owner (ownerLabel ⟨i,j⟩)=i := by decide +kernel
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
def evalEquiv (u : Fin r) : Fin (evalK u)⊕Fin (evalD u)≃Fin (evalM u) :=
  finSumFinEquiv.trans ⟨evalFwd u,evalInv u,evalLeft u,evalRight u⟩
def localEquiv (p : Fin ntr) : Fin (pk p)⊕Fin (pd p)≃Fin (pm p) :=
  evalEquiv (evalMark p)
theorem selBound : ∀p:Fin ntr,sel p<pd p := by decide +kernel
def localSel (p : Fin ntr) : Fin (pd p) := ⟨sel p,selBound p⟩
theorem actualSelLabel : ∀p:Fin ntr,mark p (localEquiv p (.inr (localSel p)))=source p := by decide +kernel
def evalBasisEquiv (u : Fin r) : Fin b≃Fin (evalK u)⊕Fin (evalS u) :=
  (finCongr (evalBasisSplit u).symm).trans finSumFinEquiv.symm
def basisEquiv (p : Fin ntr) : Fin b≃Fin (pk p)⊕Fin (ps p) :=
  evalBasisEquiv (evalMark p)
theorem basisDataByEval : ∀p:Fin ntr,basisData[p.val]! = evalBasisData[(evalMark p).val]! := by decide +kernel
theorem evalActualBasisLabel : ∀u:Fin r,∀z:Fin b,(evalBasisData[u.val]!)[z.val]! =
  Sum.elim (fun j=>ownerLabel ⟨owner u,evalEquiv u (.inl j)⟩)
    (fun j=>ownerLabel ⟨next (owner u),j⟩) (evalBasisEquiv u z) := by decide +kernel
theorem actualBasisLabel (p : Fin ntr) (z : Fin b) : basis p z=
  Sum.elim (fun j=>mark p (localEquiv p (.inl j))) (markNext p) (basisEquiv p z) := by
  unfold basis
  rw [basisDataByEval p]
  exact evalActualBasisLabel (evalMark p) z
#print axioms evalSizeSplit
#print axioms evalBasisSplit
#print axioms srcCountCorrect
#print axioms localOwnerCorrect
#print axioms evalRawBound
#print axioms evalInvBound
#print axioms evalLeft
#print axioms evalRight
#print axioms actualSelLabel
#print axioms basisDataByEval
#print axioms evalActualBasisLabel
#print axioms actualBasisLabel
end RectangularH3.FAActual13352039
