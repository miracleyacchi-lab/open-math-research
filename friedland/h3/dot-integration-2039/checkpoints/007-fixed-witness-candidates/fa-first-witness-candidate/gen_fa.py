#!/usr/bin/env python3
"""Exact *planning* + reproducible GF(2) witness/certificate source generator.

No numerical success alone is a theorem.  Generated Lean source applies the
existing FACombo systematic/plan theorems and checks every XOR consequence
in the kernel (independent leanchecker still required).  Does not alter repo.
"""
import argparse, hashlib, json, pathlib, random, time
from collections import Counter

def ceil(a,b):return -(-a//b)
def partitions(a,b,c,r,cap=None):
    L=a+b-2; E=a*b-r
    assert r==ceil(a*b*c,L+c), "not expected rank"
    assert E>0 and L>0
    def solve(Q):
        costs=[0]+[r+1]*c
        parts=[0]+[c+1]*c
        prev=[0]*(c+1)
        costs_q=[0]+[ceil(q*E,L) for q in range(1,Q+1)]
        for v in range(1,c+1):
            for q in range(1,min(v,Q)+1):
                # A repeated binary direction gives systematic arm overlap.
                # Prefer enough distinct projective binary directions.
                if costs_q[q] >= (1<<q):continue
                cost=costs[v-q]+costs_q[q]
                num=parts[v-q]+1
                if (cost,num,-q)<(costs[v],parts[v],-prev[v]):
                    costs[v]=cost;parts[v]=num;prev[v]=q
        return costs[c],prev
    if cap is None:
        lo,hi=1,c
        while lo<hi:
            mid=(lo+hi)//2
            if solve(mid)[0]<=r:hi=mid
            else:lo=mid+1
        cap=lo
    nw,prev=solve(cap)
    if nw>r:raise ValueError("quota impossible")
    out=[];v=c
    while v:
        q=prev[v];n=ceil(q*E,L)
        out.append((n,n-q));v-=q
    if nw<r:out.append((r-nw,r-nw))
    assert sum(n for n,k in out)==r and sum(k for n,k in out)+c==r
    return out

def spread(v,s):
    bits=0
    while v:
        low=v&-v;i=low.bit_length()-1
        bits|=1<<(s*i)
        v^=low
    return bits

def randnz(g,n):
    v=g.getrandbits(n)
    while v==0:v=g.getrandbits(n)
    return v

def rowstream(a,b,r,n,k,X,Y,W):
    q=n-k; ab=a*b
    Ysp=[spread(y,a) for y in Y]
    raw=[x*y for x,y in zip(X,Ysp)]
    for t in range(q):
        for u,xy in enumerate(raw):
            yield t*r+u,xy<<(t*ab)
    for u in range(n):
        wt=(1<<u) if u<q else W[u-q]
        D=spread(wt,ab)
        for i in range(a):yield r*q+u*(a+b)+i,(Ysp[u]*D)<<i
        for j in range(b):yield r*q+u*(a+b)+a+j,(X[u]*D)<<(a*j)

def witness(a,b,r,n,k,attempts,max_vars):
    q=n-k; D=a*b*q
    if q<=0:return None
    if D>max_vars:raise RuntimeError(f"D={D} exceeds configured max-vars={max_vars}")
    for trial in range(attempts):
        seed_bytes=hashlib.sha256(f"FA-v1:{a}:{b}:{r}:{n}:{k}:{trial}".encode()).digest()
        seed=int.from_bytes(seed_bytes[:8],'big'); g=random.Random(seed)
        X=[randnz(g,a) for _ in range(r)];Y=[randnz(g,b) for _ in range(r)]
        # Unit directions are the first q owners. Avoid repeated directions.
        used={1<<i for i in range(q)}
        if q+k>=(1<<q):raise ValueError('not enough distinct binary directions')
        W=[]
        while len(W)<k:
            w=randnz(g,q)
            if w in used:continue
            used.add(w);W.append(w)
        piv=[0]*D; order=[-1]*D; rank=0; xors=0
        now=time.time()
        for z,row in rowstream(a,b,r,n,k,X,Y,W):
            while row:
                j=(row&-row).bit_length()-1
                if piv[j]:
                    row^=piv[j];xors+=1
                else:
                    piv[j]=row;order[j]=z;rank+=1;break
            if rank==D:break
        print(f"candidate a={a},b={b},r={r},n={n},k={k},trial={trial},rank={rank}/{D},xor={xors},seconds={time.time()-now:.2f}",flush=True)
        if rank==D:
            # Independent replay in pivot-coordinate order, matching Lean emit.
            table=dict(rowstream(a,b,r,n,k,X,Y,W))
            chk=[];total=0
            for j,z in enumerate(order):
                row=table[z]
                while row:
                    i=(row&-row).bit_length()-1
                    if i>=j:break
                    row^=chk[i];total+=1
                assert row and i==j and row==piv[j]
                chk.append(row)
            return dict(a=a,b=b,r=r,n=n,k=k,q=q,D=D,seed=seed,
                trial=trial,X=X,Y=Y,W=W,indices=order,replay_xor=total)
    raise RuntimeError(f"NO NUMERICAL WITNESS after {attempts} seeds (not a mathematical failure)")

def pack(xs,bits):
    return hex(sum(int(x)<<(bits*i) for i,x in enumerate(xs)))

def emit_base(out,d,stage):
    a,b,r,n,k,q,D=(d[x] for x in ('a','b','r','n','k','q','D'))
    mod=f"FA2039a{a}b{b}r{r}n{n}k{k}";ns=mod; ib=max(1,max(d['indices']).bit_length())
    d['module']=mod;d['indexBits']=ib
    out.mkdir(parents=True,exist_ok=True)
    with (out/(mod+'.json')).open('w') as f:json.dump(d,f,separators=(',',':'))
    s=f"""import FABinaryFast
import FlatSweep
import Repeat
open RectangularH3 FACombo FACombo.Binary
namespace {ns}
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 90000
set_option maxHeartbeats 800000000
set_option linter.style.longLine false

def X (t : Nat) := ({pack(d['X'],a)} >>> (t*{a})) % {2**a}
def Y (t : Nat) := ({pack(d['Y'],b)} >>> (t*{b})) % {2**b}
def W (t : Nat) := ({pack(d['W'],q)} >>> (t*{q})) % {2**q}
def indices : Nat := {pack(d['indices'],ib)}

def fastEq := fa_fastEq {a} {b} {r} {q} {k} X Y W
theorem eq_fastEq (z : ℕ) : fastEq z = equations {a} {b} {r} {q} {k} X Y W z :=
  fa_eq_fastEq (by decide) (by decide) (by decide) X Y W z

abbrev Family := Fin {q} → Mat {a} {b} 2
def original := equations {a} {b} {r} {q} {k} X Y W
def Satisfies (f : Family) : Prop := ∀ z, dot f (original z)=0
def Consequence (v : Nat) : Prop := ∀ f : Family, Satisfies f → dot f v=0

theorem combine (x y : Nat) (u : Consequence x) (v : Consequence y) :
    Consequence (Nat.xor x y) := by
  intro f h
  change dot f (x ^^^ y)=0
  rw [dot_xor,u f h,v f h,zero_add]

theorem fromInput (z : Nat) : Consequence (original z) := fun _ h => h z

def Block (i j : Nat) : Prop := ∀ f : Family, Satisfies f → Below f j → Below f i

theorem singleton (i x : Nat) (u : Consequence x)
    (e : Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.add i 1)) 1) = Nat.shiftLeft 1 i) :
    Block i (Nat.add i 1) := by
  intro f h
  apply pivotRow (u f h)
  change x &&& ((1 <<< (i+1))-1) = 1 <<< i at e
  simpa only [Nat.shiftLeft_eq,one_mul] using e

theorem join (i j k : Nat) (l : Block i j) (r : Block j k) : Block i k :=
  fun f h x => l f h (r f h x)

theorem part (p : Block 0 {D}) : Part {a} {b} {r} {n} {k} := by
  apply binaryPart (q:={q}) (k:={k}) (by decide) (by decide) (by decide) X Y W
  intro f h t
  have base : Below f {D} := by
    intro u j i e
    omega
  funext j i
  exact p f h base t j i (Nat.zero_le _)

open Lean

structure Node where
  x : Expr
  proof : Expr
deriving Inhabited

def nodeOf (i row : Nat) : Node :=
  ⟨mkRawNatLit row, mkConst (.num `{ns}.piv i)⟩

def merge (l r : Node) : Node :=
  ⟨mkApp2 (mkConst ``Nat.xor) l.x r.x,
    mkApp4 (mkConst ``combine) l.x r.x l.proof r.proof⟩

def reduceTree (xs : Array Node) (lo len : Nat) : Node :=
  if len ≤ 1 then xs[lo]! else
    merge (reduceTree xs lo (len/2)) (reduceTree xs (lo+len/2) (len-len/2))
termination_by len
decreasing_by all_goals omega

def saveProof (name : Name) (type proof : Expr) : CoreM Unit :=
  if Lean.debug.skipKernelTC.get (← getOptions) then
    throwError "Kernel type checking must be enabled"
  addDecl (.thmDecl {{name,levelParams:=[],type,value:=proof}})

def oneStep (i row : Nat) : Expr :=
  let v := nodeOf i row
  let a := mkRawNatLit i
  let b := mkRawNatLit (1 <<< i)
  let e := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) b
  mkApp4 (mkConst ``singleton) a v.x v.proof e

def steps (rows : Array Nat) (lo len : Nat) : Expr :=
  if len ≤ 1 then oneStep lo rows[lo]! else
    let t := len/2
    mkApp5 (mkConst ``join) (mkRawNatLit lo) (mkRawNatLit (lo+t)) (mkRawNatLit (lo+len))
      (steps rows lo t) (steps rows (lo+t) (len-t))
termination_by len
decreasing_by all_goals omega

theorem fastInput (z : Nat) : Consequence (fastEq z) := by
  rw [eq_fastEq]
  exact fromInput z

def emit (lo stop : Nat) (title : Name) : CoreM Unit := do
  let mut rows : Array Nat := #[]
  let env ← getEnv
  for j in [:lo] do
    let nm := Name.num `{ns}.piv j
    let some c := env.find? nm | throwError "Missing pivot {{j}}"
    let some n := c.type.appArg!.rawNatLit? | throwError "Malformed pivot {{j}}"
    rows := rows.push n
  let mut cnt : Nat := 0
  for j in [lo:stop] do
    let z := (indices >>> (j*{ib})) % {2**ib}
    let mut r := fastEq z
    let mut part : Nat := 0
    let mut terms : Array Node := #[⟨mkApp (mkConst ``fastEq) (mkRawNatLit z),
       mkApp (mkConst ``fastInput) (mkRawNatLit z)⟩]
    for _ in [:j+1] do
      if r == 0 then throwError "Dependent row {{j}}"
      let low := (r ^^^ (r-1)).log2
      if low >= j then
        unless low == j do throwError "Unexpected leading coordinate {{low}}"
        break
      let v := rows[low]!
      terms := terms.push (nodeOf low v)
      r := r ^^^ v
      cnt := cnt+1
      if terms.size == 80 then
        let u := reduceTree terms 0 terms.size
        let nm := Name.num (.num `{ns}.cross j) part
        saveProof nm (mkApp (mkConst ``Consequence) (mkRawNatLit r)) u.proof
        terms := #[⟨mkRawNatLit r,mkConst nm⟩]
        part := part+1
    let got := reduceTree terms 0 terms.size
    saveProof (.num `{ns}.piv j) (mkApp (mkConst ``Consequence) (mkRawNatLit r)) got.proof
    rows := rows.push r
  saveProof title (mkApp2 (mkConst ``Block) (mkRawNatLit lo) (mkRawNatLit stop))
     (steps rows lo (stop-lo))
  logInfo m!"Verified rows [{{lo}}, {{stop}}), {{cnt}} binary additions"

end {ns}
"""
    (out/(mod+'.lean')).write_text(s)
    prev=mod;names=[]
    for start in range(0,D,stage):
        end=min(start+stage,D); stem=f'{mod}S{start}';nm=f'block{start}';names.append(nm)
        (out/(stem+'.lean')).write_text(f'import {prev}\nnamespace {ns}\nset_option Elab.async false\nset_option debug.skipKernelTC false\nset_option maxHeartbeats 1500000000\nset_option maxRecDepth 90000\nrun_cmd Lean.Elab.Command.liftCoreM (emit {start} {end} `{ns}.{nm})\n#check {nm}\nend {ns}\n')
        prev=stem
    def join(xs):
        if len(xs)==1:return xs[0]
        t=len(xs)//2
        return f'(join _ _ _ {join(xs[:t])} {join(xs[t:])})'
    final=mod+'Paid'
    (out/(final+'.lean')).write_text(f'import {prev}\nnamespace {ns}\ntheorem paid : FACombo.Part {a} {b} {r} {n} {k} := part {join(names)}\n#print axioms paid\nend {ns}\n')
    return final,f'{ns}.paid'

def main():
    p=argparse.ArgumentParser();p.add_argument('a',type=int);p.add_argument('b',type=int);p.add_argument('c',type=int);p.add_argument('r',type=int)
    p.add_argument('--plan-only',action='store_true');p.add_argument('--q-max',type=int);p.add_argument('--out',default='/tmp/h3-dot-fa-lead/generated');p.add_argument('--attempts',type=int,default=8);p.add_argument('--max-vars',type=int,default=12000);p.add_argument('--stage',type=int,default=400)
    args=p.parse_args();a,b,c,r=args.a,args.b,args.c,args.r
    N=partitions(a,b,c,r,args.q_max)
    print(f'PLAN ONLY counts: n,k={N}; repeated={Counter(N)}; max q={max(n-k for n,k in N)}')
    if args.plan_only:return
    out=pathlib.Path(args.out)
    deps={};names={}
    for n,k in sorted(set(N)):
        if n==k:continue
        d=witness(a,b,r,n,k,args.attempts,args.max_vars)
        deps[n,k],names[n,k]=emit_base(out,d,args.stage)
    agg=f'FA2039a{a}b{b}c{c}r{r}Paid'
    code='\n'.join(f'import {x}' for x in deps.values())+'\nimport Repeat\nopen RectangularH3 FACombo\n'
    code+=f'namespace {agg}\ntheorem grid : GridSpan {a} {b} {c} {r} := by\n'
    code+=f'  apply plan [{",".join("("+str(n)+","+str(k)+")" for n,k in N)}] (by decide) (by decide)\n  intro z h\n'
    code+='  simp only [List.mem_cons,List.not_mem_nil,or_false] at h\n  rcases h with '+'|'.join('rfl' for _ in N)+'\n'
    for n,k in N:code+='  · exact '+(names[n,k] if n!=k else 'pad (by decide)')+'\n'
    code+=f'#print axioms grid\nend {agg}\n'
    (out/(agg+'.lean')).write_text(code)
    print(f'NUMERICAL candidates generated; no Lean run, no proof claim. {agg}.lean')

if __name__=='__main__':main()
