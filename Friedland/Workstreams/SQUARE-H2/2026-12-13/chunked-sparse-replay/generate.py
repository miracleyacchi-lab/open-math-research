#!/usr/bin/env python3
"""Untrusted deterministic checkpoint producer for the actual selected jet minors.
The generated Lean declarations independently compare each exact state,
and reconstruct the original sparse checker proposition.
"""
from pathlib import Path
import json,sys,subprocess
root=Path("Friedland/Workstreams/SQUARE-H2/2026-12-13")
dest=Path("ResearchVerification/Friedland/SquareH2")
here=Path(__file__).resolve().parent
P=1009
def matrix(x):
    X,Y,Z,dY,dZ,py,pz=x["data"]
    h,m,r,f,N=x["h"],x["m"],x["r"],x["f"],x["N"]
    arms=3+2*m;old=r*arms
    result=[]
    for i in range(N):
        a,b,c=i//(m*m),i//m%m,i%m
        row={}
        for k,j in enumerate(x["sel"]):
            if j<old:
                t,u=divmod(j,arms)
                xx=X[3*t+a];yy=Y[t*m+b]+dY[t*m+b];zz=Z[t*m+c]+dZ[t*m+c]
                v=(yy*zz if u==a else 0) if u<3 else ((xx*zz if u-3==b else 0) if u<3+m else (xx*yy if u-3-m==c else 0))
            elif j<old+f:
                v=int(b<h and c<h and j-old==a*h*h+b*h+c)
            else:
                t,u=divmod(j-old-f,3);v=py[t*m+b]*pz[t*m+c] if u==a else 0
            if v%P:row[k]=v%P
        result.append(row)
    return result
def encode(row,n):
    code=0
    for j,v in reversed(list(row.items())):
        assert 0<=j<n and 0<v<P
        code=code*(n*P)+j*P+v
    # Exact round trip for producer diagnostics. Not used as proof.
    z=code;out=[]
    for _ in row:
        d=z%(n*P);out.append((d//P,d%P));z//=n*P
    assert z==0 and out==list(row.items())
    return f"({len(row)},{code})"
def main():
    i=int(sys.argv[1]);chunk=int(sys.argv[2]) if len(sys.argv)>2 else 16
    assert 0<=i<12 and 0<chunk<=32
    # Reuse the exact light source split, but do NOT build its monolithic check.
    subprocess.run([sys.executable,str(root/"minimal-jet-arithmetic"/"stage.py"),str(i)],check=True)
    x=json.loads((root/"restricted-direct-jet"/"audit.json").read_text())["profiles"][i]
    trace=json.loads((root/"sparse-jet-replay"/"audit.json").read_text())["profiles"][i]["trace"]
    n=x["N"];R=matrix(x);remaining={j for _,j,_ in trace}
    assert len(remaining)==n==len(trace)
    out=[f"""import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionSparseReplayChunks
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionJetTraceData

namespace ResearchVerification.Friedland.SquareH2.ChunkedJetCheck
open SparseReplay1009 SparseReplayChunks RestrictedDirectJet SparseJetUnits

def tr : List (Pivot {n}) := sparseTrace{i}
def state0 : List (Row {n}) := ofMatrix (directMinor data{i} sel{i})
"""]
    bounds=[0]
    ops=0
    for step,(r,j,u) in enumerate(trace,1):
        pivot=R[r].copy()
        assert pivot.get(j,0)*u%P==1 and set(pivot)<=remaining
        for row in R:
            q=row.get(j,0)
            if not q:continue
            for l,v in pivot.items():
                z=(row.get(l,0)-q*u*v)%P
                if z:row[l]=z
                else:row.pop(l,None)
                ops+=1
        remaining.remove(j)
        if step%chunk==0 or step==n:
            k=len(bounds);bounds.append(step)
            out.append(f"def state{k} : List (Row {n}) :=\n  decodeTable {n} (by decide) #[")
            # Bound source line length and keep Nat literals exact.
            out.extend("  "+encode(row,n)+"," for row in R)
            out.append("]\n")
    assert not remaining and all(not row for row in R)
    out.append("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    for k,(start,end) in enumerate(zip(bounds,bounds[1:])):
        out.append(f"""theorem step{k} : runPrefix state{k} ((tr.drop {start}).take {end-start})
    (tr.drop {end})=some state{k+1} := by
  decide +kernel
""")
    last=len(bounds)-1
    out.append(f"""theorem suffix{last} : replay state{last} (tr.drop {n})=true := by
  decide +kernel
""")
    for k in range(last-1,-1,-1):
        start,end=bounds[k:k+2]
        out.append(f"""theorem suffix{k} : replay state{k} (tr.drop {start})=true :=
  replay_drop _ _ tr {start} {end-start} step{k} suffix{k+1}
""")
    out.append(f"""theorem checked : check (ofMatrix (directMinor data{i} sel{i})) sparseTrace{i}=true := by
  have hc : cover tr=true := by decide +kernel
  have hr : replay state0 tr=true := by simpa only [List.drop_zero] using suffix0
  exact Bool.and_eq_true_iff.mpr ⟨hc,hr⟩
#print axioms checked
end ResearchVerification.Friedland.SquareH2.ChunkedJetCheck
""")
    src="\n".join(out)
    (dest/"SimplifiedSubmissionChunkedJetCheck.lean").write_text(src)
    (dest/"SimplifiedSubmissionSparseReplayChunks.lean").write_text((here/"SparseReplayChunks.lean").read_text())
    # Do not use the monolithic arithmetic declaration in this path.
    (dest/"SimplifiedSubmissionChunkedJetUnit.lean").write_text(f"""import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionChunkedJetCheck
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionSparseReplay1009
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedDirectJet
namespace ResearchVerification.Friedland.SquareH2.ChunkedJetCheck
open SparseReplay1009 RestrictedDirectJet SparseJetUnits
theorem unit : IsUnit ((directMinor data{i} sel{i}).map (Int.castRingHom ℂ)) :=
  complex_unit _ _ checked
#print axioms unit
end ResearchVerification.Friedland.SquareH2.ChunkedJetCheck
""")
    print("CHUNKED_PRODUCER_OK",i,n,"chunks",last,"updates",ops,"generated bytes",len(src.encode()),flush=True)
if __name__=="__main__":main()
