import U2G148
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}

def every (f:Nat→Bool):Nat→Bool
  | 0=>true
  | l+1=>every f l && f l

theorem every_in {f:Nat→Bool} (u:every f n=true) (hi:i<n):f i=true:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [every,Bool.and_eq_true] at u
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
    · exact e.symm ▸ u.2
    exact ih u.1 lt

structure Raw where
  a : Nat
  b : Nat
  k : Nat
  T : Nat
  n : Nat
  d : Nat
  ui : Nat → Nat
  uj : Nat → Nat
  X : Nat → Nat
  Y : Nat → Nat
  G : Nat → Nat
  ind : Nat → Nat
  ops : Nat → Nat
  last : Nat

namespace Raw
variable (D:Raw)
def code (l:Nat):Nat:=D.ui l*D.b+D.uj l
def bounds :Bool:=every (fun l=> decide (D.ui l<D.a ∧ D.uj l<D.b) &&
                 (decide (l+1≥D.n) || decide (D.code l<D.code (l+1)))) D.n
def gb (g t:Nat):Bool:=if t<D.T*g/D.k then false else (D.G t).testBit g
def xs (p:Nat):Nat:=pack 1 (fun l=>D.X p >>> D.ui l) D.n
def ys (p:Nat):Nat:=pack 1 (fun l=>D.Y p >>> D.uj l) D.n
def ix (i:Nat):Nat:=pack 1 (fun l=>if D.ui l=i then 1 else 0) D.n
def iy (j:Nat):Nat:=pack 1 (fun l=>if D.uj l=j then 1 else 0) D.n
def line (s p:Nat):Nat:=
  if p<D.T then D.xs p &&& D.ys p
  else if p<D.T+D.a then D.ix (p-D.T) &&& D.ys s
  else D.xs s &&& D.iy (p-(D.T+D.a))
def height:Nat:=D.T+D.a+D.b
def A (s:Nat):Nat:=pack D.n (D.line s) D.height
def R (s:Nat):Nat:=solve D.height D.n (D.A s) (D.ops s) (D.n-D.d)
def addr (s l:Nat):Nat:=row 16 l (D.ind s)%D.n
def restore (s:Nat):Nat:=
  xx (fun l=>flags D.n D.n (D.R s >>> D.addr s l)*2^(D.addr s l)) D.d
def reduced:Bool:=every (fun s=>decide (D.restore s=D.R s)) D.T

def W:Nat:=D.T*D.d
def wide (s:Nat):Nat:=pack D.W (fun i=>row D.n i (D.R s)) D.n
def tile (s:Nat):Nat:=
  xx (fun l=>flags D.n D.W (D.wide s >>> D.addr s l)*2^(s*D.d+l)) D.d
def layer (g:Nat):Nat:=xx (fun s=>if D.gb g s then D.tile s else 0) D.T
def whole:Nat:=pack (D.n*D.W) D.layer D.k
def check:Bool:=
  decide (0<D.k ∧ 0<D.n ∧ D.n≤D.W ∧ 0<D.height) && D.bounds && D.reduced &&
  decide (solve (D.k*D.n) D.W D.whole D.last D.W=0)
end Raw
end RectangularH3.U2Jan.Binary
