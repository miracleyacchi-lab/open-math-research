#!/usr/bin/env python3
"""Prepare two research-only official-format reductions from a pinned R3 artifact.
No submission, no changes to the existing proof files. The exact R3 parent and
the checker are extracted from the previous accepted artifact.
"""
import hashlib,json,re,sys,subprocess,zipfile
from pathlib import Path
ROOT="Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2.R3"
ARCHIVE="de8adf6b7cb233d4d18f22493e7c485983e864f01398424616acbd4231734760"
PARENT_SHA="1645adb5d6f41877e720c33599079804a28a31baef0821bc5b236885e58861e2"
def sha(b):return hashlib.sha256(b).hexdigest()
def need(p,msg):
    if not p:raise ValueError(msg)
def rank(a,m):
    d=a+2*m-2
    return (a*m*m+d-1)//d
def cap(a):return a+a*(a-2)**2+1
def anchor(a,m):
    return a<=m<=cap(a) and (m<a+2 or rank(a,m)<rank(a,m-2)+a)
def listlit(xs):return "(["+ ", ".join(f"({a},{m})" for a,m in xs)+"] : List (ℕ × ℕ))"
def ns(s):return "OMA.R_"+s.replace(".","_")
def main():
    zpath,table,out=map(Path,sys.argv[1:])
    need(sha(zpath.read_bytes())==ARCHIVE,"wrong previous archive")
    out.mkdir(parents=True,exist_ok=False)
    with zipfile.ZipFile(zpath) as z:
        for member in z.namelist():
            if not member.startswith("stage/") or member.endswith("/"):continue
            rel=Path(member)
            need(".." not in rel.parts,"unsafe archive")
            p=out/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(z.read(member))
        receipt=json.loads(z.read("receipt.json"))
        need(len(receipt["checks"])==3 and all(x["accepted"] for x in receipt["checks"].values()),"prior checker receipt")
    stage=out/"stage"
    parent=(stage/"reductions"/(ROOT+".lean")).read_bytes()
    need(sha(parent)==PARENT_SHA,"R3 source pin")
    need(sha(table.read_bytes())=="978b9f73676c178409225be2e65e4e3cd1f509a383c8949505314ac22890d9b0","wrong verified Square61 table")
    s=table.read_text()
    literal=s.split("def table : Array Format := #[",1)[1].split("]\n",1)[0]
    raws=[tuple(map(int,x)) for x in re.findall(r"⟨(\d+),(\d+),\d+,\d+,\d+,\d+,\d+,\d+⟩",literal)]
    need(len(raws)==len(set(raws))==61 and all(anchor(*x) for x in raws),"bad table")
    small=sorted(x for x in raws if x[0]<=13);high=sorted(x for x in raws if x[0]>=14)
    need(len(small)==40 and len(high)==21,"wrong partition")
    source=parent.decode()
    # Literal witness copied from R3.H3 (same as H4). No statement weakening.
    witness=source.split("def H3 : Prop :=\n",1)[1].split("    let r :=",1)[1].split("\ndef H4 : Prop",1)[0].strip()
    witness="    let r :="+witness
    # Restore the single space stripped immediately after :=.
    witness=witness.replace("let r :=", "let r := ",1)
    high_witness=source.split("def H4 : Prop :=\n",1)[1].split("    let r :=",1)[1].split("\ntheorem expected_step_le",1)[0].strip()
    need(witness.strip()=="let r := "+high_witness,"witness mismatch")
    small_all=[(a,m) for a in range(8,14) for m in range(a,cap(a)+1) if anchor(a,m)]
    other=sorted(set(small_all)-set(small))
    need(len(small_all)==86 and len(other)==46,"small anchor count drift")
    c3=ROOT+".H3.R1";c4=ROOT+".H4.R1"
    head=lambda rid: f"import OMAReductions.R_{ROOT.replace('.','_')}\nimport Mathlib\n\nopen scoped Nat BigOperators\nnamespace {ns(rid)}\n\n"
    def finite_h(i,rows):
        return f"def H{i} : Prop :=\n  ∀ a m : ℕ, (a,m) ∈ {listlit(rows)} →\n{witness}\n\n"
    # A per-axis bounded decidable lemma avoids one enormous search.
    lemmas=[]
    for a in range(8,14):
        all_a=[x for x in small_all if x[0]==a]
        body=f"∀ m : Fin {cap(a)+1}, {a} ≤ m.val → (m.val < {a}+2 ∨ ({a}*m.val*m.val ⌈/⌉ ({a}+m.val+m.val-2)) < ({a}*(m.val-2)*(m.val-2) ⌈/⌉ ({a}+(m.val-2)+(m.val-2)-2))+{a}) → (({a},m.val) ∈ {listlit(small)} ∨ ({a},m.val) ∈ {listlit(other)})"
        lemmas.append(f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\ntheorem anchors_{a} : {body} := by decide +kernel\n")
    # Rather than classify list membership via another huge decide, simp expands
    # the concrete per-axis list and each branch is routed to its exact list.
    bridge=f"""theorem main : H1 → H2 → {ns(ROOT)}.H3 := by
  intro h1 h2 a m ha hm ha' hc
  rcases ha with ⟨ha0,ha1⟩
  interval_cases a
"""
    for a in range(8,14):
        compact=[x for x in small if x[0]==a];others=[x for x in other if x[0]==a]
        bridge+=f"""  · rcases anchors_{a} ⟨m, by omega⟩ hm ha' with hs | hs
    · exact h1 {a} m hs
    · exact h2 {a} m hs
"""
    # Simp-based branch can be simplified using list membership union instead:
    # a decidable subset theorem maps each fixed pair directly to the union.
    # The route uses concrete membership, no proof of any witness in this file.
    txt3=head(c3)+finite_h(1,small)+finite_h(2,other)+"\n".join(lemmas)+"\n"+bridge+f"\nend {ns(c3)}\n"
    h4a=finite_h(1,high)
    b=source.split("def H4 : Prop :=\n",1)[1].split("    let r :=",1)[0]
    h4b="def H2 : Prop :=\n"+b.rstrip()+f"\n    (a,m) ∉ {listlit(high)} →\n"+witness+"\n\n"
    txt4=head(c4)+h4a+h4b+f"""theorem main : H1 → H2 → {ns(ROOT)}.H4 := by
  intro h1 h2 a m ha hm hanchor hc
  by_cases hs : (a,m) ∈ {listlit(high)}
  · exact h1 a m hs
  · exact h2 a m ha hm hanchor hc hs

end {ns(c4)}
"""
    # Make classification evidence file (not part of a submission).
    info=dict(scope="draft reductions only; neither child witnesses nor current official checker acceptance",
              parent_sha256=PARENT_SHA,compact_small=small,remaining_small=other,
              compact_high=high,anchor_counts={str(a):sum(anchor(a,m) for m in range(a,cap(a)+1)) for a in range(8,25)},
              sources={})
    for rid,txt in ((c3,txt3),(c4,txt4)):
        rel="reductions/"+rid+".lean";p=stage/rel;p.write_text(txt)
        run=subprocess.run([sys.executable,"-I","tools/lint.py",rel,"data/catalog.json"],cwd=stage,text=True,capture_output=True)
        result=json.loads(run.stdout)
        need(result["ok"],str(result))
        info["sources"][rel]=dict(bytes=p.stat().st_size,sha256=sha(p.read_bytes()),lint=result)
    (out/"anchor_candidates.json").write_text(json.dumps(info,ensure_ascii=False,indent=2)+"\n")
    print("PASS archived official lint for two research-only candidates")
if __name__=="__main__":main()
