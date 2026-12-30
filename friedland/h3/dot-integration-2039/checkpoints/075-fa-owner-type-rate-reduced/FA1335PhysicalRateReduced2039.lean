import FA1335PhysicalOwnerChecks2039

namespace RectangularH3.FAActual13352039
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

/-- A genuine lead row is a scalar times a single coordinate vector.
This compresses each kernel finite check from 13 row coordinates to its
one actual coordinate and sign; it does not replace the physical row. -/
def leadingDir (p : Fin ntr) (j : Fin r) : Fin a :=
  if alpha j<alpha (evalMark p) then dir j else dir (evalMark p)

def leadingVal (p : Fin ntr) (j : Fin r) : ℤ :=
  if j=evalMark p ∨ leadingDir p j=owner j ∨
      leadingDir p j=next (owner j) ∨ group j≠group (evalMark p) then 0
  else if Aexp p+min (beta j) (beta (evalMark p))=
      Bexp p+min (alpha j) (alpha (evalMark p)) then
    if alpha j<alpha (evalMark p) then
      if beta j<beta (evalMark p) then 1 else -1
    else if beta j<beta (evalMark p) then -1 else 1
  else 0

def expectedVal (p : Fin ntr) (j : Fin r) : ℤ :=
  if inSourceMask p j=true then sgn p else 0

theorem actualLeadDelta (p : Fin ntr) (j : Fin r) (i : Fin a) :
    leadCode p j i=if i=leadingDir p j then leadingVal p j else 0 := by
  by_cases h : i=leadingDir p j
  · subst i
    unfold leadCode leadingVal
    by_cases h' : alpha j<alpha (evalMark p) <;>
      simp [leadingDir,h']
  · unfold leadCode
    rw [if_neg h]
    by_cases h' : alpha j<alpha (evalMark p)
    · have hd : i≠dir j := by simpa [leadingDir,h'] using h
      simp [h',hd]
    · have hd : i≠dir (evalMark p) := by simpa [leadingDir,h'] using h
      simp [h',hd]

theorem expectedDelta (p : Fin ntr) (j : Fin r) (i : Fin a) :
    expectedCode p j i=if i=dest p then expectedVal p j else 0 := by
  unfold expectedCode expectedVal
  by_cases h:i=dest p <;> simp [h]

def localRateOK (p : Fin ntr) (j : Fin r) : Prop :=
  orderOK p j ∧ leadingVal p j=expectedVal p j ∧
    (leadingVal p j≠0→leadingDir p j=dest p)

instance localRateDecidable (p : Fin ntr) (j : Fin r) :
    Decidable (localRateOK p j) := by
  unfold localRateOK
  infer_instance

theorem localRateCode (p : Fin ntr) (j : Fin r) (h : localRateOK p j) (i : Fin a) :
    leadCode p j i=expectedCode p j i := by
  rw [actualLeadDelta,expectedDelta,←h.2.1]
  by_cases hz:leadingVal p j=0
  · simp [hz]
  · rw [h.2.2 hz]

def allReducedRateChecks (p : Fin ntr) : Prop :=
  localRateOK p (source p) ∧
    ∀i:Fin b,src p i=true→localRateOK p (basis p i)

instance allReducedRateDecidable (p : Fin ntr) : Decidable (allReducedRateChecks p) := by
  unfold allReducedRateChecks
  infer_instance

#print axioms actualLeadDelta
#print axioms expectedDelta
#print axioms localRateCode
end RectangularH3.FAActual13352039
