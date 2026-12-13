#!/usr/bin/env python3
"""Reproduce the all-107 actual nonzero modular specialization.
The underlying local factor and residual definitions are the retained
adapted-factor-border source. This wrapper checks the original pins.
"""
import importlib.util,json,subprocess,argparse
from pathlib import Path
from bisect import bisect_left,bisect_right
from time import perf_counter
import numpy as np
HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/"adapted-factor-border"
P=1009
def verify_blob(path,expected):
    got=subprocess.check_output(["git","hash-object",str(path)],text=True).strip()
    assert got==expected,(path,got,expected)
def load():
    verify_blob(SOURCE/"audit.json","675960de2db4b13e5448a37e5d639615a8862984")
    verify_blob(SOURCE/"verify.py","3846cb6c6dd1154efc5ac654d367f5072c4ca838")
    spec=importlib.util.spec_from_file_location("adapted",SOURCE/"verify.py")
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod,json.loads((SOURCE/"audit.json").read_text())["profiles"]
def specialize(c,off,pool,active,t=2):
    a,h,q,d,N=[c[x] for x in ("a","h","q","d","N")]
    num=(N+d-1)//d
    assert num<=q and 0<t<P
    result=[]
    for b in range(num):
        if c["kind"]=="torus":
            w=c["weights"] or [h*h*i for i in range(a)]+[h*j for j in range(h)]+list(range(h))
            w=[pow(t,b*int(e),P) for e in w]
            x,y,z=w[:a],w[a:a+h],w[a+h:]
            coeff=np.array([x[i]*y[j]*z[l]%P for i,j,l in active],np.int64)
        else:
            l=bisect_right(off,b*d)-1
            r=bisect_left(off,min(N,(b+1)*d))
            x=[1 if l<=i<r else t for i in range(a)]
            coeff=np.repeat(x,np.diff(off))
        result.append(pool[b%len(pool)]*coeff[None,:]%P)
    return np.concatenate(result,axis=0)
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--profile",type=int)
    args=parser.parse_args()
    mod,profiles=load()
    start=perf_counter();out=[]
    for i,c in enumerate(profiles):
        if args.profile is not None and args.profile!=i:continue
        c=dict(c)
        if c["kind"]=="packet":c["templates"]=c["window_templates"]
        off,pool,active,info=mod.build(c)
        M=specialize(c,off,pool,active)
        rank=mod.elim(M,c["N"])[0]
        assert rank==c["N"],(c["a"],c["m"],rank)
        out.append((i,c["a"],c["m"],len(M),c["N"],rank))
        print("PASS",*out[-1],flush=True)
    if args.profile is None:
        assert len(out)==107 and sum(x[4] for x in out)==30778 and sum(x[3] for x in out)==31654
    print("ALL_OK",len(out),"profiles",perf_counter()-start,"seconds; arithmetic only, not Lean",flush=True)
if __name__=="__main__":main()
