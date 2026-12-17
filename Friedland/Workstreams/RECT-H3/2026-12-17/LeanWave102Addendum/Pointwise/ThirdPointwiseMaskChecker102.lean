import Mathlib.Data.Nat.Basic

namespace RectangularH3.ThirdGap.Pointwise
structure Cert where
  a : Nat
  b : Nat
  mask : Nat
  deriving DecidableEq, Repr

def ceil (x y : Nat) : Nat := (x+y-1)/y
def c (u : Cert) : Nat := u.a+u.b+1
def L (u : Cert) : Nat := u.a+u.b-2
def R (u : Cert) : Nat := ceil (u.a*u.b*c u) (L u+c u)
def M (u : Cert) (i : Nat) : Nat := (i+1)*R u/u.a-i*R u/u.a
def prev (u : Cert) (i : Nat) : Nat := (i+u.a-1)%u.a
def next (u : Cert) (i : Nat) : Nat := (i+1)%u.a
def D (u : Cert) (i : Nat) : Nat := M u i+M u (next u i)-u.b
def K (u : Cert) (i : Nat) : Nat := u.b-M u i
def e (u : Cert) (i : Nat) : Nat := c u-(M u i+M u (prev u i))
def Xplus (u : Cert) (i : Nat) : Nat := K u i*e u i+M u i+M u (prev u i)
def X (u : Cert) (i : Nat) : Nat := Xplus u i-R u
def bit (u : Cert) (i : Nat) : Nat := if u.mask.testBit i then 1 else 0

structure Row where
  i : Nat
  m : Nat
  d : Nat
  K : Nat
  e : Nat
  Xplus : Nat
  X : Nat
  bit : Nat
  deriving Repr

def rows (u : Cert) : List Row :=
  (List.range u.a).map (fun i => ⟨i,M u i,D u i,K u i,e u i,Xplus u i,X u i,bit u i⟩)

def rawBounds (u : Cert) (r : Row) : Bool :=
  decide (0 < r.m ∧ 0 < r.K ∧ 5 ≤ r.e ∧
    (r.d = 1 ∨ r.d = 2) ∧ u.b ≤ M u r.i + M u (next u r.i) ∧
    R u ≤ r.Xplus)

def checkClass (a j : Nat) (S Q : List Nat) : Bool :=
  let n := S.length
  let cost := 2*j+1
  let s := S.foldl max 0
  let q := Q.foldl max 0
  decide (4 ≤ n ∧ n ≤ a ∧ S.sum = Q.sum ∧
    cost*(a+n-1)+(s+2*q) ≤ Q.sum ∧
    cost*(a+n-1)+(2*s+q) ≤ Q.sum) &&
    S.all (fun m => decide (((a-1)/n+2)*cost ≤ m)) &&
    Q.all (fun x => decide (2*cost ≤ x))

def check (u : Cert) : Bool :=
  let rows := rows u
  let S₁ := (rows.filter (fun r => r.d == 1)).map Row.m
  let S₂ := (rows.filter (fun r => r.d == 2)).map Row.m
  let N₂ := S₂.sum
  let T := S₁.sum+2*N₂
  let Xtot := (rows.map Row.X).sum
  let sig := T-Xtot
  let indexed := rows.map (fun r =>
    let Z := r.X + (r.i+1)*sig/u.a-r.i*sig/u.a
    let q₂ := Z*N₂/T + r.bit
    (r,Z,q₂))
  let Q₁ := indexed.map (fun v => v.2.1-2*v.2.2)
  let Q₂ := indexed.map (fun v => v.2.2)
  decide (9 ≤ u.a ∧ u.a ≤ u.b ∧
    c u < (u.a-1)*(u.b-1) ∧ c u ≤ R u ∧ u.mask < 2^u.a ∧
    R u=(rows.map Row.m).sum ∧ 0 < T ∧ Xtot ≤ T ∧
    R u*L u = c u*(u.a*u.b-R u)+sig) &&
  rows.all (rawBounds u) &&
  indexed.all (fun v =>
    let r := v.1
    let Z := v.2.1
    let q₂ := v.2.2
    let q₁ := Z-2*q₂
    decide (2*q₂ ≤ Z ∧ r.X ≤ q₁+2*q₂ ∧
      2*ceil q₁ r.e+3*ceil q₂ r.e ≤ r.K)) &&
  checkClass u.a 1 S₁ Q₁ && checkClass u.a 2 S₂ Q₂

theorem chunkSound {data : List Cert} (h : data.all check = true)
    {u : Cert} (hu : u ∈ data) : check u = true :=
  (List.all_eq_true.mp h) u hu

end RectangularH3.ThirdGap.Pointwise
