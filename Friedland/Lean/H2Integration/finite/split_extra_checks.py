"""Optional second-stage memory relief for archived square H2 seeds.

Keep every input array, endpoint, and SeedRecord field. Isolate the existing
restriction equalities and use the existing FinIntervals theorem for the
mask and label comparisons. This is a NEW proof candidate until Lean checks
it. Apply only after matching the original archived grouped-source digest.
"""
import re
from fin_intervals import certify

PREFIX="ResearchVerification.Friedland.SquareH2.PivotWitness.Mark."

def require(ok,msg):
    if not ok: raise ValueError(msg)

def edit_section(raw, ns, edit):
    head="namespace "+ns+"\n"
    tail="\nend "+ns+"\n"
    require(raw.count(head)==raw.count(tail)==1,"unexpected namespace "+ns)
    i=raw.index(head)+len(head)
    j=raw.index(tail,i)
    return raw[:i]+edit(raw[i:j])+raw[j:]

def split_checks(raw,key,case,limit=32):
    require(limit>0 and key==f"{case['a']}_{case['m']}","invalid case")
    a,n,u=case["a"],case["templates"],case["N"]
    stats={}
    def weight(s):
        old="theorem layout : masksAgree label mask := by decide +kernel"
        require(s.count(old)==1,"unexpected layout "+key)
        # masksAgree is the existing definition, not a new predicate assumption.
        pred="_root_.Friedland.Word.digit (mask (label i)) i.val = _root_.Friedland.Word.B-1"
        new=certify("maskRange",u,pred,limit)+\
            "theorem layout : masksAgree label mask := maskRange"
        stats["mask_indices"]=u
        return s.replace(old,new,1)
    def closing(s):
        old=(f"theorem labels : (fun z=>(idx z).1)=W{key}.label := by\n"
             f"  have h:∀ z,(idx z).1=W{key}.label z:=by decide +kernel\n"
             "  exact funext h")
        require(s.count(old)==1,"unexpected labels "+key)
        new=certify("labelRange",u,f"(idx i).1=W{key}.label i",limit)+\
            f"theorem labels : (fun z=>(idx z).1)=W{key}.label := funext labelRange"
        s=s.replace(old,new,1)
        pattern=r"(?m)^    · have he : (Restrict"+re.escape(key)+r"t(\d+)g(\d+)\.x)=dZ (\d+) := by decide \+kernel$"
        equations=[]
        pairs=set()
        def isolate(m):
            name,t,i,j=m.groups()
            t,i,j=map(int,(t,i,j))
            require(i==j and 0<=t<n and 0<=i<a and (t,i) not in pairs,"wrong restriction index "+key)
            pairs.add((t,i))
            lemma=f"restrictAgreement{t}_{i}"
            equations.append(f"theorem {lemma} : {name}=dZ {i} := by decide +kernel\n")
            return m.group().removesuffix("by decide +kernel")+lemma
        s=re.sub(pattern,isolate,s)
        require(pairs=={(t,i) for t in range(n) for i in range(a)},"incomplete restriction comparison "+key)
        require(s.count("theorem complete :")==1,"unexpected complete declaration")
        s=s.replace("theorem complete :","".join(equations)+"\ntheorem complete :",1)
        stats.update(label_indices=u,restriction_equalities=len(pairs))
        return s
    new=edit_section(raw,PREFIX+"W"+key,weight)
    new=edit_section(new,PREFIX+"Close"+key,closing)
    # FinIntervals is already imported by the archived partitioned generator.
    require("import FinIntervals\n" in raw,"missing interval dependency")
    require(new.count("theorem verified_"+key+" : compactCheck ")==raw.count("theorem verified_"+key+" : compactCheck "),
            "changed endpoint inventory")
    return new,stats
