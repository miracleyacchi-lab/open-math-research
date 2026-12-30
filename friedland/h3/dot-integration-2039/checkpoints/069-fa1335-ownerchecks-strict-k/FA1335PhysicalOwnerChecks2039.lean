import FA1335PhysicalData2039
namespace RectangularH3.FAActual13352039
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
theorem sourceOwner : ∀p:Fin ntr,owner (source p)=owner (evalMark p)  := by decide +kernel
theorem complementSame : ∀p:Fin ntr,∀i:Fin b,src p i=true→ owner (basis p i)=owner (evalMark p)  := by decide +kernel
theorem complementNext : ∀p:Fin ntr,∀i:Fin b,src p i=false→ owner (basis p i)=next (owner (evalMark p))  := by decide +kernel
theorem slopesDistinct : ∀j u:Fin r,j≠u→group j=group u→beta j≠beta u  := by decide +kernel
theorem velocitiesDistinct : ∀j u:Fin r,j≠u→group j=group u→alpha j≠alpha u  := by decide +kernel
theorem sourceNotEval : ∀p:Fin ntr,source p≠evalMark p  := by decide +kernel
theorem sgnNonzero : ∀p:Fin ntr,sgn p≠0  := by decide +kernel
abbrev Pair := {q:Fin r×Fin r // owner q.1=owner q.2}
def l (q : Pair) : Fin r := q.val.1
def u (q : Pair) : Fin r := q.val.2
def q0 (p : Fin ntr) : Pair := ⟨(source p,evalMark p),sourceOwner p⟩
def qs (p : Fin ntr) (i : Fin b) : Pair :=
  if h:src p i=true then ⟨(basis p i,evalMark p),complementSame p i h⟩ else q0 p
theorem l_q0 : ∀p,l (q0 p)=source p := fun _=>rfl
theorem u_q0 : ∀p,u (q0 p)=evalMark p := fun _=>rfl
theorem l_qs : ∀p i,src p i=true→l (qs p i)=basis p i := by intro p i h; simp [qs,h,l]
theorem u_qs : ∀p i,src p i=true→u (qs p i)=evalMark p := by intro p i h; simp [qs,h,u]
#print axioms sourceOwner
#print axioms complementSame
#print axioms complementNext
#print axioms slopesDistinct
#print axioms velocitiesDistinct
#print axioms sourceNotEval
#print axioms sgnNonzero
#print axioms l_qs
#print axioms u_qs
end RectangularH3.FAActual13352039
