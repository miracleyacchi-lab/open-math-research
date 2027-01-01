import Init
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000

def A (x l P n:Nat):Nat:=
  if x=0 ∨ l=0 then 0
  else if P≤l ∨ x≤n then min x n * min l P
  else min (P*n) (l*max n (min x (P-3)))

def anyV (f:Nat→Bool):Nat→Bool
  | 0=>false
  | n+1=>f n || anyV f n

def row (P d Q e x l v:Nat):Nat:=A v l P (d+1)+A (x-v) l Q (e+1)
def col (P d Q e x l v:Nat):Nat:=A x v P (d+1)+A x (l-v) Q (e+1)
def glue (P d Q e x l v:Nat):Nat:=
  let w:=x-1-v
  min (A (v+1) l P (d+1)+A (w+1) l Q (e+1)) (A v l P (d+1)+A w l Q (e+1)+l)

def leaf (P d Q e x l W:Nat):Bool:=
  let goal:=x*l-W
  decide (goal=0) ||
  decide (l≤P ∧ l≤Q ∧ P*(d+1)≤(P-3)*l ∧ Q*(e+1)≤(Q-3)*l ∧ goal≤P*(d+1)+Q*(e+1)) ||
  anyV (fun v=>decide (goal≤row P d Q e x l v)) (x+1) ||
  anyV (fun v=>decide (goal≤col P d Q e x l v)) (l+1) ||
  anyV (fun v=>decide (goal≤glue P d Q e x l v)) x

def test (P d Q e l:Nat) (M F:Nat→Nat):Nat→Nat→Nat→Bool
  | 0,x,W=>leaf P d Q e x l W
  | n+1,x,W=>
    if x*l≤W then true
    else if M n=0 ∧ F n=0 then test P d Q e l M F n x W
    else test P d Q e l M F n x (W+M n) && test P d Q e l M F n (x-F n) W

def allV (f:Nat→Bool):Nat→Bool
  | 0=>true
  | n+1=>allV f n && f n

def sumV (f:Nat→Nat):Nat→Nat
  | 0=>0
  | n+1=>sumV f n+f n

def next (a i:Nat):Nat:=if i+1<a then i+1 else 0
def prev (a i:Nat):Nat:=if i=0 then a-1 else i-1
def count (a r i:Nat):Nat:=(i+1)*r/a-i*r/a
def shared (a b r i:Nat):Nat:=count a r i+count a r (next a i)-b
def spare (a b r i:Nat):Nat:=count a r i-(shared a b r i+shared a b r (prev a i))
def K (a b r g:Nat):Nat:=b-count a r g
def ell (a c r g:Nat):Nat:=c-(count a r g+count a r (prev a g))

structure Plan where
  i:Nat→Nat
  j:Nat→Nat
  P:Nat→Nat
  Q:Nat→Nat

def active (u:Plan) (g t:Nat):Nat:=
  if t=u.i g then u.P g else if t=u.j g then u.Q g else 0

def M (a r:Nat) (u:Plan) (g t:Nat):Nat:=
  if t=g ∨ t=prev a g then 0 else count a r t-active u g t

def F (a b r:Nat) (u:Plan) (g t:Nat):Nat:=
  if t=g ∨ t=prev a g then 0 else spare a b r t-(active u g t-shared a b r t)

def valid (a b c r:Nat) (u:Plan) (g:Nat):Bool:=
  let i:=u.i g
  let j:=u.j g
  let p:=u.P g
  let q:=u.Q g
  let d:=shared a b r i
  let e:=shared a b r j
  decide (i<a ∧ j<a ∧ i≠g ∧ j≠g ∧ i≠j ∧ next a i≠g ∧ next a j≠g ∧
    p≤count a r i ∧ q≤count a r j ∧
    p-d≤spare a b r i ∧ q-e≤spare a b r j ∧ d+1≤p ∧ e+1≤q ∧ 2≤ell a c r g) &&
  test p d q e (ell a c r g) (M a r u g) (F a b r u g) a (K a b r g) 0

def load (a r:Nat) (u:Plan) (t:Nat):Bool:=
  decide (sumV (fun g=>if u.i g=t then u.P g else 0) a+
    sumV (fun g=>if u.j g=t then u.Q g else 0) a≤count a r t)

def pass (a b c r:Nat) (u:Plan):Bool:=
  decide (3≤a ∧ 0<c ∧ a*b≤2*r ∧ 3*r≤a*(2*b) ∧ 2*r≤a*c) &&
  allV (valid a b c r u) a && allV (load a r u) a

def rotate (a r:Nat) (p:Nat→Nat):Plan:=
  let i:=fun g=>prev a (prev a g)
  let j:=fun g=>prev a (i g)
  ⟨i,j,fun g=>p (i g),fun g=>count a r (j g)-p (j g)⟩

def trial:Plan:=rotate 5 46 (fun j=>[4,6,4,4,5][j]?.getD 0)
theorem trial_ok : pass 5 16 25 46 trial=true:=by decide +kernel
#print axioms trial_ok
end RectangularH3.U2Jan.Num120
