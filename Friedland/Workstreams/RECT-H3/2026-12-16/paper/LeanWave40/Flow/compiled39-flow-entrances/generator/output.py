import json
from pathlib import Path

P=65537
def inverse(A):
    n=len(A)
    B=[a[:]+[int(j==i) for j in range(n)] for i,a in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n)if B[j][i]%P)
        B[i],B[j]=B[j],B[i]
        B[i]=[v*pow(B[i][i],-1,P)%P for v in B[i]]
        for h in range(n):
            if h==i:continue
            m=B[h][i]
            B[h]=[(x-m*y)%P for x,y in zip(B[h],B[i])]
    assert all(b[:n]==[int(i==j) for j in range(n)] for i,b in enumerate(B))
    V=[b[n:] for b in B]
    assert all(sum(V[i][w]*A[w][u]for w in range(n))%P==int(i==u) for i in range(n)for u in range(n))
    return V
def code(row):
    width=max(1,max(row).bit_length())
    assert min(row)>=0
    v=sum(x<<(width*i)for i,x in enumerate(row))
    return 'nth %d 0x%x'%(width,v)
def table(M):
    assert len(set(map(len,M)))==1
    width=len(M[0])
    # One natural per row reduces the amount of large integer shifting.
    return 'fun i u => '+code([x for row in M for x in row])+f' ({width}*i+u)'
def write_plan(name,rows):
    a,b,c,d=map(list,zip(*rows))
    return f"""def {name} : Plan where
  kind := {code(a)}
  first := {code(b)}
  arg := {code(c)}
  bit := fun i => {code(d)} i == 1
"""
def produce(data):
    q,p,E,F,Z,W,X=[data[tag]for tag in ('q','p','E','free','Z','V','X')]
    j=len(p);t=len(E);s=2*j+t-2;n=2*j*s+2
    labels=[(x+b)%q for x in p for b in range(2)]+E
    missing=sorted(set(labels)-{0})
    C=sorted(set(range(q))-set(missing))
    assert C[0]==0 and len(C)==q-s
    def route(x):
        if x in C and x:return 2,0,C.index(x),0
        if x in E:return 1,0,E.index(x),0
        idx=labels.index(x,1)
        return 0,idx//2,0,idx%2
    def law(i,u,h):
        return W[i][(u+h)%q]*Z[i][h]
    def a(i,e,h):return X[i][E.index(e)]*law(i,e,h)
    def star(i,b,u,h,l):
        return a(i,u,h)*int((h!=l or b)and (l-h)%q<(u-p[i])%q)
    def mixed(i,r,b,u,h):
        w=p[i]+b
        return sum(star(i,b,u,h,l)*(64//law(i,w,l))*law(r,w,l)for l in C)
    plan=[];A=[]
    for i in range(j):
        for b,e in enumerate(E):
            plan.append((0,i,b,0));A.append([a(i,u,h)*int(e==u)for u,h in F])
        for l in missing:
            plan.append((1,i,l,0));A.append([star(i,1,u,h,l) for u,h in F])
        for r in range(j):
            if r!=i:
                for b in range(2):
                    plan.append((2,i,r,b));A.append([mixed(i,r,b,u,h)for u,h in F])
    plan.append((3,0,0,0));A.append([star(0,0,u,h,0)for u,h in F])
    A.append([int(e==E[0]and h==0)for e,h in F])
    V=inverse(A)
    assert len(A)==n and min(min(l)for l in A)>=0
    for vec in ([[star(0,0,u,h,l) for u,h in F]for l in C if l]+
            [[star(r,b,u,h,0)for u,h in F]for r in range(j)for b in range(2)if r or b]+
            [[int(u==e and h==0) for u,h in F]for e in E]):
        assert sum(a*w[-1]for a,w in zip(vec,V))%P
    l=q//4;r=l+q//2
    suffix=f'A{s+2}J{j}Q{q}'
    name='WideForest'+suffix+'39'
    lines=f"""import EchoForestTicket39

/-! Compressed immutable seed {suffix}.  Raw tables are untrusted:
all nine public obligations are proved by natural kernel reduction. -/
namespace RectangularH3.Wide29.Forest39.Raster.{suffix}

def B : Sheet {j} {t} {len(C)} {q} {n} where
  P := {code([x%q for x in p])}
  U := {code(E)}
  C := {code(C)}
  X := {table(X)}
  V := {table([[x-1 for x in row]for row in W])}
  Z := {table([[row[i]-1 for i in C]for row in Z])}
  row := {code([E.index(u)for u,h in F])}
  col := {code([C.index(h)for u,h in F])}

def D : Notches where
  l := {l}
  r := {r}
  whereAt := fun z => if z then {C.index(r)} else {C.index(l)}

"""
    lines+=write_plan('T',[route(x)for x in range(q)])+'\n'+write_plan('L',plan)
    lines+=f"""
def A : Nat → Nat → Nat := {table(A)}
def V : Nat → Nat → Nat := {table(V)}

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem a₁ : B.basic := by decide +kernel
theorem a₂ : B.anchors D := by decide +kernel
theorem a₃ : B.contacts D=true := by decide +kernel
theorem a₄ : B.flats D=true := by decide +kernel
theorem a₅ : run {q} (fun x => B.reaches T x)=true := by decide +kernel
theorem a₆ : B.clear 64=true := by decide +kernel
theorem a₇ : run {n-1} (fun i => B.matchesRow 64 A L i)=true := by decide +kernel
theorem a₈ : B.answer 65537 V := by decide +kernel
theorem a₉ : run {n} (fun i => inverse 65537 {n} A V i)=true := by decide +kernel

theorem checked : Ticket 65537 64 B D T L A V := ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩

#print axioms checked
end RectangularH3.Wide29.Forest39.Raster.{suffix}
"""
    target=Path(name+'.lean')
    if target.exists():assert target.read_text()==lines
    else:target.write_text(lines)
    print(name,len(lines))
