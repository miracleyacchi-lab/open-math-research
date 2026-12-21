from pathlib import Path
from hashlib import sha256
from time import perf_counter
import json,sys
p,out,log=map(Path,sys.argv[1:])
h=sha256(p.read_bytes()).hexdigest()
assert h=='9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830'
wanted={('pairs','0'),('window','0')} | {('slice',str(i)) for i in range(7)}
tables={}
for s in p.open():
    if s.startswith('kernel '): key=tuple(s.split()[1:])
    if key in wanted and s.startswith(('mat basis ','mat input ')):
        kind=s.split()[1]
        m,n,*data=map(int,s.split()[2:])
        assert len(data)==m*n
        tables[key,kind]=[data[i*n:(i+1)*n] for i in range(m)]
P=1009
powpm=lambda t:pow(48271,t,2147483647)
w=[1]+[powpm(375*49+12+i)%P for i in range(1,38)]
N=tables[('pairs','0'),'basis']
ss=[sum(w[j]*N[6*38+j][k] for j in range(38)) for k in range(57)]
rr=[t%P for t in ss];qq=[t//P for t in ss]
weights=[1+powpm(437*49+i+1)%1008 for i in range(7)]
arch=tables[('window','0'),'input']
expected=[weights[i]*sum(rr[t]*tables[('slice',str(i)),'basis'][t][k] for t in range(57))%P
          for i in range(7) for k in range(8)]
assert expected==arch[5]
B=tables[('window','0'),'basis']
m,n=len(arch),len(arch[0]);f=len(B[0]);rank=n-f
def mul(X,Y): return [[sum(v*Y[k][j] for k,v in enumerate(row))%P for j in range(len(Y[0]))] for row in X]
def inv(X):
    n=len(X)
    M=[row[:]+[int(i==j) for j in range(n)] for i,row in enumerate(X)]
    for j in range(n):
        i=next(i for i in range(j,n) if M[i][j])
        M[i],M[j]=M[j],M[i]
        q=pow(M[j][j],-1,P)
        M[j]=[(q*a)%P for a in M[j]]
        for i in range(n):
            if i!=j and M[i][j]:
                a=M[i][j]
                M[i]=[(x-a*y)%P for x,y in zip(M[i],M[j])]
    return [r[n:] for r in M]
# Recover the *actual pivot order* from original kernel trace, not from equal rows.
for line in p.open():
    if line.startswith('kernel '): active=line.startswith('kernel window 0\n')
    if active and line.startswith('mat input '): piv=[]; order=list(range(m))
    if active and line.startswith('pivot '):
        b,j,i,_=map(int,line.split()[1:]);piv.append(j);order[i],order[b]=order[b],order[i]
rows=order[:rank]
assert len(piv)==rank
free=[j for j in range(n) if j not in piv]
assert all(B[j][k]==int(i==k) for i,j in enumerate(free) for k in range(f))
s=perf_counter();AN=mul(arch,B);old=perf_counter()-s
assert all(not any(row) for row in AN)
s=perf_counter();I=inv([[arch[i][j] for j in piv] for i in rows]); R=mul(I,[arch[i] for i in rows]);new=perf_counter()-s
assert all(R[i][j]==int(i==k) for i in range(rank) for k,j in enumerate(piv))
assert all(R[i][j]==(-B[piv[i]][k])%P for i in range(rank) for k,j in enumerate(free))
log.write_text(json.dumps(dict(status="finite-field numeric only; operations include inverse on normalized candidate, not on AN-only original",
                               trace_sha256=h,window_rows=m,window_cols=n,rank=rank,free=f,
                               physical_formula_sample_row=5,matched_window_coefficients=len(expected),
                               old_AN_output=m*f,normalized_output=rank*n,
                               square_selected_product=rank**2,old_AN_only_seconds=old,normalized_and_inverse_seconds=new),indent=2)+"\n")
def decl(n,sz,l):
    return f'def {n} (j : Fin {sz}) : Nat := (#[{",".join(map(str,l))}] : Array Nat)[j.val]!\n'
s=Path(__file__).with_name("D8FirstWindowCRow1248.template").read_text()
s=s.replace("@DATA@",decl("weight375_1248",38,w)+decl("row375_1248",57,rr)+decl("carry375_1248",57,qq))
out.write_text(s)
