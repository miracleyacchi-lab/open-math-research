"""Finite bases for the stated uniform residue-anchor growth reduction.

Own third factors are fixed once: a projective frame for C=tau-1,
and the first tau coordinate vectors for C>=tau. First factors are
distinct points on a fixed conic, so no proportional marked factors
are introduced by a coefficient sampler. Only B factors and probes
use one deterministic seed per prescribed shape. No retries.
"""
from pathlib import Path
from random import Random
import hashlib
import json
import numpy as np
from verify_anchor4_bases import unit, tensor, rref, determinant_mod, digest

PRIMES = (1009, 1013)

def configuration(s, n, h, c):
    tau, b, t = 3+s, 2*n+s+2+h, 3*n+s
    p = t-tau
    D = 3*b*c-tau*(b+c+1)-p*c
    efloor, eceil = D//3, (D+2)//3
    assert D >= 0
    seed_text = f"residue-anchor-fixed-pattern-v1:20261208:s={s}:n={n}:h={h}:c={c}"
    seed = int.from_bytes(hashlib.sha256(seed_text.encode()).digest()[:8], "big")
    rng = Random(seed)
    def vec(d):
        return [rng.randint(1,19) for _ in range(d)]
    own=[]
    for i in range(tau):
        z=unit(c,i) if i<c else [1]*c
        lam=i+1
        own.append({"A":[1,lam,lam*lam], "B":vec(b), "C":z})
    extra=[]
    for i in range(p):
        lam=tau+i+1
        extra.append({"A":[1,lam,lam*lam], "B":vec(b)})
    return {"s":s,"n":n,"h":h,"tau":tau,"total_marked_pairs":t,
            "dimensions":[3,b,c],"C_only_count":p,"signed_corank":D,
            "thresholds":sorted(set([0,efloor,eceil])),
            "seed_text":seed_text,"seed_integer":str(seed),"retries":0,
            "own":own,"C_only":extra,
            "A_only":[{"B":vec(b),"C":vec(c)} for _ in range(eceil)],
            "first_factor_rule":"(1,lambda,lambda^2), lambda=1,...,3n+s",
            "third_factor_rule":"coordinate frame plus all-ones if tau=c+1"}

def columns(cfg):
    _,b,c=cfg["dimensions"]
    base=[]
    for p in cfg["own"]:
        x,y,z=p["A"],p["B"],p["C"]
        base.extend(tensor(unit(3,i),y,z) for i in range(3))
        base.extend(tensor(x,unit(b,i),z) for i in range(b))
        base.extend(tensor(x,y,unit(c,i)) for i in range(c))
    for p in cfg["C_only"]:
        base.extend(tensor(p["A"],p["B"],unit(c,i)) for i in range(c))
    blocks=[[tensor(unit(3,i),p["B"],p["C"]) for i in range(3)]
            for p in cfg["A_only"]]
    return base,blocks

def verify(cfg,prime):
    base,blocks=columns(cfg)
    ambient=int(np.prod(cfg["dimensions"]))
    records=[]
    for e in cfg["thresholds"]:
        cols=base+[v for block in blocks[:e] for v in block]
        matrix=np.array(cols,dtype=np.int64).T
        _,ci=rref(matrix,prime)
        _,ri=rref(matrix[:,ci].T,prime)
        det=determinant_mod(matrix[np.ix_(ri,ci)],prime)
        assert det
        expected=ambient-max(0,cfg["signed_corank"]-3*e)
        records.append({"E":e,"rank":len(ci),"expected_rank":expected,
                        "minor_rows":ri,"minor_columns":ci,
                        "minor_determinant_mod_prime":det,
                        "integer_matrix_sha256":digest(matrix.tolist())})
    return {"configuration":cfg,"prime":prime,"threshold_records":records,
            "status":"PASS" if all(r["rank"]==r["expected_rank"] for r in records)
                    else "RANK_DROP",
            "scope":"Finite actual base for a separately justified uniform growth; not parameter-scan extrapolation."}

def main():
    out=Path(__file__).with_name("anchor_residue_results")
    out.mkdir(exist_ok=True)
    summary=[]
    for s in (1,2):
        for n in (2,3,4):
            for h in (0,1,2):
                for c in (s+2,s+3,s+4):
                    cfg=configuration(s,n,h,c)
                    for prime in PRIMES:
                        result=verify(cfg,prime)
                        name=f"s{s}_n{n}_h{h}_c{c}_mod{prime}.json"
                        (out/name).write_text(json.dumps(result,indent=2)+"\n")
                        brief={"s":s,"n":n,"h":h,"c":c,"prime":prime,
                               "status":result["status"],
                               "thresholds":cfg["thresholds"],
                               "ranks":[r["rank"] for r in result["threshold_records"]],
                               "expected":[r["expected_rank"] for r in result["threshold_records"]],
                               "file":name}
                        summary.append(brief)
                        print(json.dumps(brief),flush=True)
    (out/"VERIFICATION.json").write_text(json.dumps(summary,indent=2)+"\n")

if __name__=="__main__":
    main()
