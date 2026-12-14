#!/usr/bin/env python3
"""Candidate alternative square H2 root: independent width growth and anchors.

The existing checked R2 and its H1 remain unchanged. R3 is only a research
candidate, not a submitted or accepted reduction. Reuse the exact verified
R2.H1 proof body, including the universal width theorem, and the archived
arithmetic induction lemmas, without weakening the literal target.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

BASE=Path(__file__).resolve().parents[1]
PART=BASE/"partial"
ROOT="Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2"
PARENT="OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2"
OLD=ROOT+".R2"
NEW=ROOT+".R3"
NS="OMA.R_"+NEW.replace(".","_")
FC="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PINS={"reductions/"+OLD+".lean":"dcb490352df83f2db8cf047dbae68823f1c85e3b",
      "proofs/"+OLD+".H1.lean":"55a74688bea473958daf1e92c6d936b481656e17"}

def need(ok,msg):
    if not ok: raise RuntimeError(msg)

def blob(b):
    return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()

def sha(b):
    return hashlib.sha256(b).hexdigest()

def read(rel):
    b=(PART/rel).read_bytes()
    need(blob(b)==PINS[rel],"changed archived submission "+rel)
    return b.decode()

def expected(a,m):
    return f"(({a})*({m})*({m}) ⌈/⌉ (({a})+({m})+({m})-2))"

def anchor(a,m):
    return f"({a} ≤ {m} ∧ ({m} < {a}+2 ∨ {expected(a,m)} < {expected(a,'('+m+'-2)')}+{a}))"

def replace_apps(s,name,n,render):
    # All archived arguments are identifiers or balanced parenthesized terms.
    pattern=re.compile(r"\b"+re.escape(name)+r"\s+")
    out=[];pos=0
    while (m:=pattern.search(s,pos)) is not None:
        out.append(s[pos:m.start()]);i=m.end();args=[]
        for _ in range(n):
            while i<len(s) and s[i].isspace(): i+=1
            if s[i]=="(":
                j=i;d=0
                while j<len(s):
                    if s[j]=="(": d+=1
                    elif s[j]==")":
                        d-=1
                        if d==0: break
                    j+=1
                need(d==0,"unbalanced "+name)
                args.append(s[i:j+1]);i=j+1
            else:
                t=re.match(r"[A-Za-z_][A-Za-z_0-9']*",s[i:])
                need(t is not None,"unexpected argument of "+name)
                args.append(t.group(0));i+=len(t.group(0))
        out.append(render(*args));pos=i
    out.append(s[pos:])
    return "".join(out)

def make():
    prior=read("reductions/"+OLD+".lean")
    priorproof=read("proofs/"+OLD+".H1.lean")
    header=prior[:prior.index("/-")].replace(OLD.replace(".","_"),NEW.replace(".","_"))
    h1=prior[prior.index("def H1 : Prop :="):prior.index("def H2 : Prop :=")]
    witness=h1[h1.index("    let r :="):].strip()
    # The same bounded integer witness with an arbitrary width variable.
    # Replace standalone m only (do not alter math identifiers).
    def w(m):
        return re.sub(r"\bm\b",m,witness)
    def ind(s,spaces):
        return "\n".join(" "*spaces+l.strip() if i==0 else " "*spaces+l for i,l in enumerate(s.splitlines()))
    h2="def H2 : Prop :=\n  ∀ a m : ℕ, 8 ≤ a → a ≤ m →\n    "+expected("a","m+2")+" = "+expected("a","m")+"+a →\n    ("+w("m")+") →\n    "+w("(m+2)")+"\n\n"
    def seed(number,region):
        return f"def H{number} : Prop :=\n  ∀ a m : ℕ, {region} → a ≤ m →\n    (m < a+2 ∨ {expected('a','m')} < {expected('a','m-2')}+a) →\n    m ≤ a+a*(a-2)*(a-2)+1 →\n    "+w("m")+"\n\n"
    h3=seed(3,"(8 ≤ a ∧ a ≤ 13)")
    h4=seed(4,"14 ≤ a")

    # These are the original checked arithmetic arguments. A reduction
    # cannot declare extra definitions or notation; expand just the two
    # definitional abbreviations, leaving their actual proofs intact.
    start=priorproof.index("theorem expected_step_le ")
    end=priorproof.index("def BoundedSquare ",start)
    ar=priorproof[start:end]
    ar=ar[:ar.index("theorem expected_border_budget ")]+ar[ar.index("theorem anchor_bounded "):]
    ar=ar.replace("dsimp [r, expected]","dsimp [r]")
    ar=ar.replace("  unfold expected at ⊢\n","").replace("  unfold expected\n","")
    ar=replace_apps(ar,"expected",2,expected)
    ar=replace_apps(ar,"Anchor",2,anchor)
    need("def " not in ar and not re.search(r"\bexpected\b|\bAnchor\b",ar),"unexpanded arithmetic")
    main=f"""theorem main : H1 → H2 → H3 → H4 → {PARENT} := by
  intro hsmall hg hsmallSeed hlargeSeed a m ha hm hc hx h5 h6 h7
  by_cases hs : a = 3 ∨ a = 4
  · exact hsmall a m ha hm hc hx h5 h6 h7 hs
  have ha8 : 8 ≤ a := by omega
  let P : ℕ → Prop := fun s =>
    {w("s")}
  change P m
  refine all_widths_of_anchors a ha P ?_ ?_ m hm
  · intro s h cap
    by_cases hh : a ≤ 13
    · exact hsmallSeed a s ⟨ha8,hh⟩ h.1 h.2 cap
    · exact hlargeSeed a s (by omega) h.1 h.2 cap
  · intro s h he hp
    exact hg a s ha8 h he hp

end {NS}
"""
    root=header+"/- Width-two growth and bounded anchor witnesses, from the archived exact proof. -/\n\n"+h1+h2+h3+h4+ar+"\n"+main
    # The previously checked proof contains the complete universal width
    # theorem. For H1 only the import and target namespace are renamed.
    # For H2 retain precisely the same body and use its width_step theorem.
    oldns="OMA.R_"+OLD.replace(".","_")
    oldimport="import OMAReductions.R_"+OLD.replace(".","_")
    newimport="import OMAReductions.R_"+NEW.replace(".","_")
    need(priorproof.count(oldimport)==1 and priorproof.count(oldns+".H1")==1,"old proof boundary")
    h1proof=priorproof.replace(oldimport,newimport).replace(oldns+".H1",NS+".H1")
    body=h1proof[:h1proof.rindex("theorem OMA.solution :")]
    h2proof=body+f"""theorem OMA.solution : {NS}.H2 := by
  intro a m ha hm hr h
  exact ResearchVerification.Friedland.UniversalSquareGrowth.width_step a m
    (by omega) (by omega) hm hr h
"""
    files={"reductions/"+NEW+".lean":root,
           "proofs/"+NEW+".H1.lean":h1proof,
           "proofs/"+NEW+".H2.lean":h2proof}
    for rel,s in files.items():
        need(len(s.encode())<=512*1024,"oversize "+rel)
    for i,s in enumerate((h1,h2,h3,h4),1):
        need(len(s.split(":=",1)[1].strip())<=2000,"oversize child "+str(i))
    return files

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fc",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--upstream",type=Path,required=True)
    a=ap.parse_args()
    fc,out=a.fc.resolve(),a.out.resolve()
    need(not out.exists(),"fresh output required")
    out.mkdir(parents=True)
    stage=out/"stage";stage.mkdir()
    mf=PART/"evidence/manifest.json"
    need(blob(mf.read_bytes())=="4a370d104ed7be5acc199dc300e1f9c2bb4a265a","changed upstream manifest")
    m=json.loads(mf.read_bytes())
    need(subprocess.check_output(["git","-C",str(fc),"rev-parse","HEAD"],text=True).strip()==FC==m["formal_conjectures"],"wrong FC pin")
    for n in ("lean-toolchain","lake-manifest.json"):
        need((fc/n).read_bytes()==subprocess.check_output(["git","-C",str(fc),"show","HEAD:"+n]),"changed "+n)
    for n,h in m["official_inputs"].items():
        b=(a.upstream/n).read_bytes()
        need(blob(b)==h,"changed upstream source "+n)
        dst=stage/n;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b)
    files=make()
    receipt={"scope":"alternative root and two children only; both anchor families remain open",
             "official_submission":False,"existing_R2_unchanged":True,
             "upstream":m["upstream"],"fc":FC,"sources":{},"checks":{}}
    for n,s in files.items():
        p=stage/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
        receipt["sources"][n]={"sha256":sha(p.read_bytes()),"bytes":p.stat().st_size}
    env=dict(os.environ,OMA_FC=str(fc),OMA_LINT_MERGED="1",LEAN_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1")
    for k in ("OMA_FC_TEMPLATE","OMA_FC_SHARED_SOURCES","LEAN_PATH"):env.pop(k,None)
    version=subprocess.check_output(["lean","--version"],cwd=fc,env=env,text=True).strip()
    need("version 4.33.1," in version,"wrong Lean")
    receipt["lean"]=version
    def save():
        (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    save()
    for i,n in enumerate(files):
        v=out/f"verdict-{i}.json";log=out/f"checker-{i}.log"
        t=time.monotonic()
        with log.open("w") as f:
            proc=subprocess.run(["/usr/bin/time","-v","bash","tools/check.sh",n,str(v)],cwd=stage,env=env,stdout=f,stderr=subprocess.STDOUT)
        d=json.loads(v.read_bytes()) if v.is_file() else {}
        ok=proc.returncode==0 and d.get("file")==n and d.get("verdict")=="accepted" and d.get("ok") is True and not d.get("errors")
        receipt["checks"][n]={"accepted":ok,"returncode":proc.returncode,"verdict":d,"seconds":round(time.monotonic()-t,3),"log_sha256":sha(log.read_bytes())}
        save()
        print(n,"PASS" if ok else "FAIL",flush=True)
        if not ok:
            print(log.read_text(errors="replace")[-10000:],flush=True)
            return 1
    return 0

if __name__=="__main__":
    raise SystemExit(main())
