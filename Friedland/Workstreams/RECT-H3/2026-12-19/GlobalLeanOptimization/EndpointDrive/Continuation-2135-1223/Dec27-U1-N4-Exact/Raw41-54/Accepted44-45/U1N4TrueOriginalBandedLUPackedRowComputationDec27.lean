import Mathlib.Data.Nat.Basic
namespace RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
/-- One correctly aligned packed dot product across the exact raw U
rows. Lower coefficients are original 10-bit digits (1009 prime), upper
rows use 32-bit native result slots. No unsafe computation or axiom. -/
def loTimesUpper32 (u : Array Nat) : Nat → Nat → Nat → Nat
 | _,_,0 => 0
 | lo,s,n+1 => (lo%1024)*u[s]! + 4294967296*(loTimesUpper32 u (lo/1024) (s+1) n)
structure TrueRow where
 lo : Nat
 start : Nat
 len : Nat
 actual : Nat
 quo : Nat
def actualPackedRowOkay (u : Array Nat)(c:TrueRow):Bool:=
 loTimesUpper32 u c.lo c.start c.len == c.actual + 1009*c.quo
end RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
