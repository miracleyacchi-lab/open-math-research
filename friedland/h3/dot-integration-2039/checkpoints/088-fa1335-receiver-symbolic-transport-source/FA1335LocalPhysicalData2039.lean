import FA1335PhysicalOwnerChecks2039
import FAFullPacket1335Labels
namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M d ownerLabel)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def evalEData : Array (Array Nat) := #[#[0,3,4,5,6,1,2],#[1,3,4,5,6,0,2],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,3,4,5,6,7,1,2],#[1,3,4,5,6,7,0,2],#[2,3,4,5,6,7,0,1],#[0,1,2,3,6,7,4,5],#[0,1,2,4,6,7,3,5],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,4,5,7,6,3],#[0,3,4,5,6,1,2],#[1,3,4,5,6,0,2],#[2,3,4,5,6,0,1],#[0,1,2,3,6,4,5],#[0,1,2,4,6,3,5],#[0,1,2,5,6,3,4],#[0,1,2,5,6,3,4],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[2,3,4,6,7,5,0,1],#[1,2,3,4,7,5,6,0],#[0,3,4,5,6,7,1,2],#[1,3,4,5,6,7,0,2],#[2,3,4,5,6,7,0,1],#[0,1,2,3,6,7,4,5],#[0,1,2,4,6,7,3,5],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,4,5,7,6,3],#[0,3,4,5,6,1,2],#[1,3,4,5,6,0,2],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[0,1,2,3,4,5,6],#[0,1,2,3,5,4,6],#[0,1,2,3,6,4,5],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[2,3,4,6,7,5,0,1],#[1,2,3,4,7,5,6,0],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,3,4,5,6,7,1,2],#[1,3,4,5,6,7,0,2],#[2,3,4,5,6,7,0,1],#[0,1,2,3,6,7,4,5],#[0,1,2,4,6,7,3,5],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,4,5,7,6,3]]
def evalInvData : Array (Array Nat) := #[#[0,5,6,1,2,3,4],#[5,0,6,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,6,7,1,2,3,4,5],#[6,0,7,1,2,3,4,5],#[6,7,0,1,2,3,4,5],#[0,1,2,3,6,7,4,5],#[0,1,2,6,3,7,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,7,3,4,6,5],#[0,5,6,1,2,3,4],#[5,0,6,1,2,3,4],#[5,6,0,1,2,3,4],#[0,1,2,3,5,6,4],#[0,1,2,5,3,6,4],#[0,1,2,5,6,3,4],#[0,1,2,5,6,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[6,7,0,1,2,5,3,4],#[7,0,1,2,3,5,6,4],#[0,6,7,1,2,3,4,5],#[6,0,7,1,2,3,4,5],#[6,7,0,1,2,3,4,5],#[0,1,2,3,6,7,4,5],#[0,1,2,6,3,7,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,7,3,4,6,5],#[0,5,6,1,2,3,4],#[5,0,6,1,2,3,4],#[5,6,0,1,2,3,4],#[5,6,0,1,2,3,4],#[0,1,2,3,4,5,6],#[0,1,2,3,5,4,6],#[0,1,2,3,5,6,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[6,7,0,1,2,5,3,4],#[7,0,1,2,3,5,6,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,5,6,7,1,2,3,4],#[5,0,6,7,1,2,3,4],#[5,6,0,7,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[5,6,7,0,1,2,3,4],#[0,6,7,1,2,3,4,5],#[6,0,7,1,2,3,4,5],#[6,7,0,1,2,3,4,5],#[0,1,2,3,6,7,4,5],#[0,1,2,6,3,7,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,6,7,3,4,5],#[0,1,2,7,3,4,6,5]]

def evalBasisData : Array (Array (Fin r)) := #[#[0,3,4,5,6,7,8,9,10,11,12,13,14],#[1,3,4,5,6,7,8,9,10,11,12,13,14],#[2,3,4,5,6,7,8,9,10,11,12,13,14],#[2,3,4,5,6,7,8,9,10,11,12,13,14],#[2,3,4,5,6,7,8,9,10,11,12,13,14],#[2,3,4,5,6,7,8,9,10,11,12,13,14],#[2,3,4,5,6,7,8,9,10,11,12,13,14],#[7,11,12,13,14,15,16,17,18,19,20,21,22],#[8,11,12,13,14,15,16,17,18,19,20,21,22],#[9,11,12,13,14,15,16,17,18,19,20,21,22],#[10,11,12,13,14,15,16,17,18,19,20,21,22],#[10,11,12,13,14,15,16,17,18,19,20,21,22],#[10,11,12,13,14,15,16,17,18,19,20,21,22],#[10,11,12,13,14,15,16,17,18,19,20,21,22],#[10,11,12,13,14,15,16,17,18,19,20,21,22],#[15,19,20,21,22,23,24,25,26,27,28,29,30],#[16,19,20,21,22,23,24,25,26,27,28,29,30],#[17,19,20,21,22,23,24,25,26,27,28,29,30],#[18,19,20,21,22,23,24,25,26,27,28,29,30],#[18,19,20,21,22,23,24,25,26,27,28,29,30],#[18,19,20,21,22,23,24,25,26,27,28,29,30],#[18,19,20,21,22,23,24,25,26,27,28,29,30],#[18,19,20,21,22,23,24,25,26,27,28,29,30],#[23,26,27,28,29,30,31,32,33,34,35,36,37],#[24,26,27,28,29,30,31,32,33,34,35,36,37],#[25,26,27,28,29,30,31,32,33,34,35,36,37],#[23,24,25,26,29,30,31,32,33,34,35,36,37],#[23,24,25,27,29,30,31,32,33,34,35,36,37],#[23,24,25,28,29,30,31,32,33,34,35,36,37],#[23,24,25,28,29,30,31,32,33,34,35,36,37],#[23,24,25,27,28,30,31,32,33,34,35,36,37],#[31,34,35,36,37,38,39,40,41,42,43,44,45],#[32,34,35,36,37,38,39,40,41,42,43,44,45],#[33,34,35,36,37,38,39,40,41,42,43,44,45],#[31,32,33,34,37,38,39,40,41,42,43,44,45],#[31,32,33,35,37,38,39,40,41,42,43,44,45],#[31,32,33,36,37,38,39,40,41,42,43,44,45],#[31,32,33,36,37,38,39,40,41,42,43,44,45],#[38,42,43,44,45,46,47,48,49,50,51,52,53],#[39,42,43,44,45,46,47,48,49,50,51,52,53],#[40,42,43,44,45,46,47,48,49,50,51,52,53],#[41,42,43,44,45,46,47,48,49,50,51,52,53],#[41,42,43,44,45,46,47,48,49,50,51,52,53],#[41,42,43,44,45,46,47,48,49,50,51,52,53],#[41,42,43,44,45,46,47,48,49,50,51,52,53],#[41,42,43,44,45,46,47,48,49,50,51,52,53],#[46,50,51,52,53,54,55,56,57,58,59,60,61],#[47,50,51,52,53,54,55,56,57,58,59,60,61],#[48,50,51,52,53,54,55,56,57,58,59,60,61],#[49,50,51,52,53,54,55,56,57,58,59,60,61],#[49,50,51,52,53,54,55,56,57,58,59,60,61],#[49,50,51,52,53,54,55,56,57,58,59,60,61],#[48,49,50,52,53,54,55,56,57,58,59,60,61],#[47,48,49,50,53,54,55,56,57,58,59,60,61],#[54,57,58,59,60,61,62,63,64,65,66,67,68],#[55,57,58,59,60,61,62,63,64,65,66,67,68],#[56,57,58,59,60,61,62,63,64,65,66,67,68],#[54,55,56,57,60,61,62,63,64,65,66,67,68],#[54,55,56,58,60,61,62,63,64,65,66,67,68],#[54,55,56,59,60,61,62,63,64,65,66,67,68],#[54,55,56,59,60,61,62,63,64,65,66,67,68],#[54,55,56,58,59,61,62,63,64,65,66,67,68],#[62,65,66,67,68,69,70,71,72,73,74,75,76],#[63,65,66,67,68,69,70,71,72,73,74,75,76],#[64,65,66,67,68,69,70,71,72,73,74,75,76],#[64,65,66,67,68,69,70,71,72,73,74,75,76],#[62,63,64,65,66,69,70,71,72,73,74,75,76],#[62,63,64,65,67,69,70,71,72,73,74,75,76],#[62,63,64,65,68,69,70,71,72,73,74,75,76],#[69,73,74,75,76,77,78,79,80,81,82,83,84],#[70,73,74,75,76,77,78,79,80,81,82,83,84],#[71,73,74,75,76,77,78,79,80,81,82,83,84],#[72,73,74,75,76,77,78,79,80,81,82,83,84],#[72,73,74,75,76,77,78,79,80,81,82,83,84],#[72,73,74,75,76,77,78,79,80,81,82,83,84],#[71,72,73,75,76,77,78,79,80,81,82,83,84],#[70,71,72,73,76,77,78,79,80,81,82,83,84],#[77,81,82,83,84,85,86,87,88,89,90,91,92],#[78,81,82,83,84,85,86,87,88,89,90,91,92],#[79,81,82,83,84,85,86,87,88,89,90,91,92],#[80,81,82,83,84,85,86,87,88,89,90,91,92],#[80,81,82,83,84,85,86,87,88,89,90,91,92],#[80,81,82,83,84,85,86,87,88,89,90,91,92],#[80,81,82,83,84,85,86,87,88,89,90,91,92],#[80,81,82,83,84,85,86,87,88,89,90,91,92],#[85,89,90,91,92,93,94,95,96,97,98,99,100],#[86,89,90,91,92,93,94,95,96,97,98,99,100],#[87,89,90,91,92,93,94,95,96,97,98,99,100],#[88,89,90,91,92,93,94,95,96,97,98,99,100],#[88,89,90,91,92,93,94,95,96,97,98,99,100],#[88,89,90,91,92,93,94,95,96,97,98,99,100],#[88,89,90,91,92,93,94,95,96,97,98,99,100],#[88,89,90,91,92,93,94,95,96,97,98,99,100],#[93,96,97,98,99,100,0,1,2,3,4,5,6],#[94,96,97,98,99,100,0,1,2,3,4,5,6],#[95,96,97,98,99,100,0,1,2,3,4,5,6],#[93,94,95,96,99,100,0,1,2,3,4,5,6],#[93,94,95,97,99,100,0,1,2,3,4,5,6],#[93,94,95,98,99,100,0,1,2,3,4,5,6],#[93,94,95,98,99,100,0,1,2,3,4,5,6],#[93,94,95,97,98,100,0,1,2,3,4,5,6]]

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
theorem evalActualBasisLabel : ∀u:Fin r,∀z:Fin b,evalBasisData[u.val]![z.val]! =
  Sum.elim (fun j=>ownerLabel ⟨owner u,evalEquiv u (.inl j)⟩)
    (fun j=>ownerLabel ⟨next (owner u),j⟩) (evalBasisEquiv u z) := by decide +kernel
theorem actualBasisLabel (p : Fin ntr) (z : Fin b) : basis p z=
  Sum.elim (fun j=>mark p (localEquiv p (.inl j))) (markNext p) (basisEquiv p z) := by
  unfold basis
  rw [basisDataByEval p]
  exact evalActualBasisLabel (evalMark p) z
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
