import U2TrimInit
import U2Paged
open Lean Lean.Elab.Term
namespace RectangularH3.U2Jan.Trim
open Binary
set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 4800000

def batch (w n : Nat) : Nat → Nat → Option Nat
 | 0, z => some z
 | k+1,z =>
    let p := w-(n+k+1)
    if z.testBit p then batch w n k (drop w z p) else none

theorem chain {w n t z y : Nat} (check : batch w n t z=some y) :
    Trim.run w (n+t) z=Trim.run w n y := by
  induction t generalizing z with
  | zero =>
    simp only [batch,Option.some.injEq] at check
    rw [check,Nat.add_zero]
  | succ k ih =>
    rw [batch] at check
    rw [Nat.add_succ,Trim.run]
    split at check
    next h => rw [if_pos h];exact ih check
    contradiction

theorem portion {w n upper t z y : Nat} (eq : upper=n+t) (check : batch w n t z=some y) :
    Trim.run w upper z=Trim.run w n y := by rw [eq];exact chain check

def selected (a b c r X T Y Z seed i : Nat) :=
  Double.expanded a b c r X T Y Z (row 32 i seed % (r*(a+b+c)+r*(a+b+c)))

elab "trimStart% " a:num b:num c:num r:num X:num T:num Y:num Z:num seed:num len:num : term => do
  let n := a.getNat*(b.getNat*c.getNat)
  let f := selected a.getNat b.getNat c.getNat r.getNat X.getNat T.getNat Y.getNat Z.getNat seed.getNat
  return mkRawNatLit (pack (n+n) f len.getNat)

elab "trimBatch% " w:num n:num t:num prev:ident : term => do
  let nm ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo prev
  let some (.defnInfo c) := (← getEnv).find? nm | throwError "need previous data"
  let some z := c.value.rawNatLit? | throwError "need previous literal"
  let some y := batch w.getNat n.getNat t.getNat z | throwError "candidate has a zero pivot"
  return mkRawNatLit y
#print axioms portion
end RectangularH3.U2Jan.Trim
