"""One explicit structural perturbation of failed fixed-conic configurations.

Original failures remain immutable. For every failing shape use the same
predeclared rule on its C-only first factors: (1,l,l^2)->(1,l,l^2+l^3).
There is no sampler invocation and no retry loop. Success is recorded only
for this literal new integer configuration and the stated nonzero minors.
"""
from pathlib import Path
import copy
import json
from verify_anchor_residue_bases import verify, PRIMES

def main():
    root=Path(__file__).parent
    original=root/"anchor_residue_results"
    out=root/"anchor_residue_repairs"
    out.mkdir(exist_ok=True)
    summary=json.loads((original/"VERIFICATION.json").read_text())
    failed=sorted({(r["s"],r["n"],r["h"],r["c"]) for r in summary if r["status"]!="PASS"})
    records=[]
    for s,n,h,c in failed:
        source=f"s{s}_n{n}_h{h}_c{c}_mod1009.json"
        cfg=copy.deepcopy(json.loads((original/source).read_text())["configuration"])
        changes=[]
        for i,pair in enumerate(cfg["C_only"]):
            old=list(pair["A"])
            lam=old[1]
            pair["A"]=[1,lam,lam*lam+lam*lam*lam]
            changes.append({"C_only_index":i,"before":old,"after":pair["A"]})
        cfg["structural_perturbation"]={"source_file":source,
                "rule":"C-only first factor (1,l,l^2) replaced by (1,l,l^2+l^3)",
                "new_random_draws":0,"changes":changes,
                "diagnostic_scope":"Break the imposed common-conic restriction; no generic-defect claim follows from the original drop."}
        for prime in PRIMES:
            result=verify(cfg,prime)
            name=f"s{s}_n{n}_h{h}_c{c}_cubic_mod{prime}.json"
            (out/name).write_text(json.dumps(result,indent=2)+"\n")
            brief={"s":s,"n":n,"h":h,"c":c,"prime":prime,
                   "status":result["status"],"thresholds":cfg["thresholds"],
                   "ranks":[r["rank"] for r in result["threshold_records"]],
                   "expected":[r["expected_rank"] for r in result["threshold_records"]],
                   "file":name}
            records.append(brief)
            print(json.dumps(brief),flush=True)
    (out/"VERIFICATION.json").write_text(json.dumps(records,indent=2)+"\n")

if __name__=="__main__":
    main()
