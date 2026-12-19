"""Generate finite arithmetic benchmarks from pinned interval-generator
masks. No histogram is included in the Lean benchmark source."""
import pathlib,sys
orig,gen,out=sys.argv[1:4]
code=pathlib.Path(gen).read_text().split('cnt=Counter()',1)[0]
sys.argv=[sys.argv[0],orig]
G={}
exec(code,G)
def runs(lo,hi,mask):
    z=[]
    for j in range(lo,hi):
        b=(mask>>j)&1
        if z and z[-1][0]==b:z[-1]=(b,z[-1][1]+1)
        else:z.append((b,1))
    return '['+', '.join(f'({str(bool(b)).lower()},{k})' for b,k in z)+']'
def shape(a,b,c):
    M,K,d,e,X=G['g']['graph'](a,b,c-(a+b-2))
    S=[m*k for m,k in zip(M,d)]
    sig=sum(S)-sum(X)
    z=0;U=[]
    for i in range(a):
        r=(i+2)%a;z+=S[i]-X[r]-(r+1)*sig//a+r*sig//a;U.append(z)
    assert z==0
    lam=(min(x-y for x,y in zip(S,U))-min(U))//2
    P=[G['packet'](M[i],d[i],K[(i+2)%a],K[(i+3)%a],U[i]+lam) for i in range(a)]
    return M,K,d,e,P
shapes=[(25,75,155),(31,93,190),(47,141,323)]
data=[shape(*s) for s in shapes]
header='''import CenteredRunCompression
namespace RectangularH3.Centered
set_option maxRecDepth 4000
def runLabelPair (d : Nat) (primary : Bool) (C T : List (Bool × Nat)) :=
  ticketRuns d primary 0 0 C ++ ticketRuns d primary 0 0 T
theorem run_check_bench (d1 d2 K e : Nat)
    (C1 T1 C2 T2 : List (Bool × Nat))
    (h : runSupportCheck (runLabelPair d1 true C1 T1) (runLabelPair d2 false C2 T2) K e = true) :
    ∀ t ≤ K+1, paddedRuns e t (runLabelPair d1 true C1 T1) +
      paddedRuns e (K+1-t) (runLabelPair d2 false C2 T2) ≤ e :=
  paddedRuns_of_check _ _ _ _ h
'''
for N in (0,8,16):
    s=[header]
    for n in range(N):
        si,g=n%3,n//3
        a,b,c=shapes[si]
        M,K,d,e,P=data[si]
        i,j=(g-2)%a,(g-3)%a
        r=[]
        for i1 in (i,j):
            q,mask=P[i1][2:4];m=M[i1];k=m-q
            r.extend([runs(0,k,mask),runs(k,m,mask)])
        s.append(f'set_option linter.defProp false in\ndef bench{i}_{a}_{g} :=\n  run_check_bench {d[i]} {d[j]} {K[g]} {e[g]} '+'\n    '.join(r)+' (by decide +kernel)\n')
    if N:s.append(f'#print axioms bench{i}_{a}_{g}\n')
    s.append('end RectangularH3.Centered\n')
    pathlib.Path(out,f'CenteredRunBench{N:02}.lean').write_text(''.join(s))
