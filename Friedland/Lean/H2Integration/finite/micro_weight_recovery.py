#!/usr/bin/env python3
"""Apply an exact, narrow adapter to the pinned existing seed recovery driver.
The generated driver lives beside its imports in a disposable checkout.
The original theorem statements and driver are kept; heavy proof bodies are refined.
"""
import hashlib
from pathlib import Path
import runpy
import sys

# Refinement of the archived 23_23 weight intervals only. The original
# statement and all non-weight declarations are retained. Each small
# leaf is checked using the same original predicate and actual Fin index.
import re

_LEAF = re.compile(
    r"(theorem (weightRangeFrom(\d+)Len(\d+)) : "
    r"_root_\.Friedland\.FinIntervals\.holds weightRangeRow \3 \4 \(by decide\) := )"
    r"by\n  unfold _root_\.Friedland\.FinIntervals\.holds weightRangeRow\n"
    r"  decide \+kernel(?=\n|$)")
_DECL = re.compile(r"(?m)^(?:def|theorem|abbrev|lemma) [A-Za-z_][A-Za-z_0-9']*\b")
_NS = "_root_.Friedland.FinIntervals"

def _micro_proofs(match, limit):
    original, name, start, count = match.group(1,2,3,4)
    start,count=int(start),int(count)
    assert count>limit and start>=0 and start+count<=1044
    leaves=[]
    joins=[]
    def rec(s,k,root=False):
        label=name if root else f"{name}MicroFrom{s}Len{k}"
        lhs=(original if root else
             f"theorem {label} : {_NS}.holds weightRangeRow {s} {k} (by decide) := ")
        if k<=limit:
            assert not root
            leaves.append((s,k,lhs+f"by\n  unfold {_NS}.holds weightRangeRow\n  decide +kernel\n"))
        else:
            l=k//2
            a,b=rec(s,l),rec(s+l,k-l)
            joins.append(lhs+f"{_NS}.join weightRangeRow {s} {l} {k-l} (by decide) {a} {b}\n")
        return label
    assert rec(start,count,True)==name
    assert [i for s,k,_ in leaves for i in range(s,s+k)]==list(range(start,start+count))
    return [p for _,_,p in leaves], "".join(joins)

def refine_weight(files,chunks,case,limit=4):
    if case!="23_23": return files,chunks
    assert limit in (1,2,4,8)
    out={}
    metadata=[]
    for module,raw in files.items():
        matches=[m for m in _LEAF.finditer(raw) if int(m.group(4))>limit]
        if not matches:
            out[module]=raw
            continue
        assert module.startswith("SeedGroup6Part1_")
        # Keep the exact surrounding namespace header, options, and imports.
        decls=list(_DECL.finditer(raw))
        assert decls and raw.count("\nsection\n")==1 and raw.endswith(
            "\nend ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W23_23\nend\n")
        footer="\nend ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W23_23\nend\n"
        head=raw[:decls[0].start()]
        imports, section=head.split("\nsection\n",1)
        assert all(x.startswith("import ") for x in imports.splitlines() if x)
        assert all(not x.strip() or x.startswith(("namespace ","open ","set_option "))
                   for x in section.splitlines())
        body=raw[decls[0].start():-len(footer)]
        start=decls[0].start()
        pieces=[]
        ordinary=[]
        def flush():
            if ordinary:
                pieces.append("".join(ordinary))
                ordinary.clear()
        for i,decl in enumerate(decls):
            end=decls[i+1].start() if i+1<len(decls) else len(raw)-len(footer)
            src=raw[decl.start():end]
            m=_LEAF.match(src)
            if m and int(m.group(4))>limit:
                flush()
                leaves,joins=_micro_proofs(m,limit)
                pieces.extend(leaves)
                # The root declaration has the exact original type. Preserve
                # all trailing commands or spacing, including axiom prints.
                pieces.append(joins+src[m.end():])
            else:
                if "weightRangeFrom" in src[:100] and "decide +kernel" in src:
                    # Do not silently accept an unrecognized large leaf.
                    assert m is not None, "unrecognized weight leaf"
                if "decide +kernel" in src:
                    flush()
                    pieces.append(src)
                else:
                    ordinary.append(src)
        flush()
        assert pieces
        previous=None
        names=[]
        for i,p in enumerate(pieces):
            n=module if i==len(pieces)-1 else f"{module}Micro{i}"
            assert n not in files or n==module
            assert n not in out
            h=imports.rstrip("\n")+"\n"
            if previous: h+="import "+previous+"\n"
            out[n]=h+"\nsection\n"+section+p.rstrip("\n")+footer
            names.append(n)
            previous=n
        metadata.append({"original_module":module,"refined_modules":names,
                         "leaf_count":len(matches),"max_rows":limit})
    if not metadata: raise RuntimeError("no archived weight interval matched")
    return out,{"original_chunks":chunks,"weight_refinements":metadata}



# The split pilot isolated layout as the actual memory bottleneck. Refine
# that single declaration without changing any previously checked module.
def refine_layout(files, chunks, case, limit=32):
    if case!="23_23": return files,chunks
    name="SeedGroup6Part1_2Micro1"
    raw=files[name]
    old="theorem layout : masksAgree label mask := by decide +kernel"
    assert raw.count(old)==1
    head,tail=raw.split(old)
    footer="\nend ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W23_23\nend\n"
    assert tail==footer
    imports,section=head.split("\nsection\n",1)
    assert all(x.startswith("import ") for x in imports.splitlines() if x)
    assert all(not x.strip() or x.startswith(("namespace ","open ","set_option "))
               for x in section.splitlines())
    n=1044
    assert 0<limit<n
    leaves=[]
    joins=[]
    def rec(s,k):
        label=f"layoutRangeFrom{s}Len{k}"
        lhs=f"theorem {label} : {_NS}.holds layoutRangeRow {s} {k} (by decide) := "
        if k<=limit:
            leaves.append((s,k,lhs+f"by\n  unfold {_NS}.holds layoutRangeRow\n  decide +kernel\n"))
        else:
            l=k//2
            a,b=rec(s,l),rec(s+l,k-l)
            joins.append(lhs+f"{_NS}.join layoutRangeRow {s} {l} {k-l} (by decide) {a} {b}\n")
        return label
    root=rec(0,n)
    assert [i for s,k,_ in leaves for i in range(s,s+k)]==list(range(n))
    # The exact predicate is the unfolded original masksAgree, not a new
    # test or an approximation to the original mask requirement.
    pieces=["def layoutRangeRow (j : Fin 1044) : Prop :=\n  digit (mask (label j)) j.val = B - 1\n"]
    pieces.extend(p for _,_,p in leaves)
    pieces.append("".join(joins)+
        "theorem layout : masksAgree label mask := by\n"+
        f"  exact {_NS}.close layoutRangeRow (by decide) {root}\n")
    out={}
    names=[]
    for module,src in files.items():
        if module!=name:
            out[module]=src
            continue
        previous=None
        for i,p in enumerate(pieces):
            m=name if i==len(pieces)-1 else f"{name}Layout{i}"
            assert m not in out and (m not in files or m==name)
            h=imports.rstrip("\n")+"\n"
            if previous: h+="import "+previous+"\n"
            out[m]=h+"\nsection\n"+section+"open _root_.Friedland.Word _root_.Friedland.Word.Plane\n"+p.rstrip("\n")+footer
            previous=m
            names.append(m)
    assert names[-1]==name
    assert all(out[m]==src for m,src in files.items() if m!=name)
    chunks=dict(chunks,layout_refinement={"original_module":name,
        "refined_modules":names,"n":n,"leaf_count":len(leaves),"max_columns":limit})
    return out,chunks


def main():
    here=Path(__file__).resolve().parent
    source=(here/"recover_seed_batch.py").read_bytes()
    assert hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()=="603feda54bf036b1c2446c4760e62821b8a5c8a4"
    s=source.decode()
    def replace(old,new):
        nonlocal s
        if s.count(old)!=1: raise RuntimeError("changed adapter anchor: "+old[:80])
        s=s.replace(old,new)
    replace("from assemble_case import bundle","from assemble_case import bundle\nfrom split_seed_modules import split_group\nfrom micro_weight_recovery import refine_weight, refine_layout")
    replace('        generated[name] = sha(g)', '''        original_hash=sha(g)
        # Keep all fifteen kernel-checked original grouped modules unchanged.
        if k in {"13_108","9_28","8_34","11_26","10_36","10_24",
                 "13_258","13_153","20_21","18_21","16_20","14_22","14_23","10_76","11_23"}:
            generated[name]=original_hash
        else:
            files,chunks=split_group(name,g.read_text(),k)
            files,chunks=refine_weight(files,chunks,k)
            files,chunks=refine_layout(files,chunks,k)
            report.setdefault("split_cases",{})[k]={"original":original_hash,"chunks":chunks,"modules":{}}
            for m,src in files.items():
                p=work/(m+".lean")
                if m!=name and p.exists(): raise RuntimeError("split name collision "+m)
                p.write_text(src)
                generated[m]=sha(p)
                report["split_cases"][k]["modules"][m]=generated[m]''')
    replace('    def run_phase(cmd, cwd, log, seconds):', '''    cap=["sudo","-n","systemd-run","--quiet","--scope",
         "-p","MemoryMax=9G","-p","MemorySwapMax=0","-p","OOMPolicy=kill",
         "--uid="+str(os.getuid()),"--gid="+str(os.getgid()),"--"]
    carry=["/usr/bin/env"]+[k+"="+env[k] for k in
        ("PATH","HOME","ELAN_HOME","LEAN_PATH","LEAN_NUM_THREADS","OPENBLAS_NUM_THREADS",
         "OMP_NUM_THREADS","MKL_NUM_THREADS","LD_LIBRARY_PATH") if k in env]
    need(subprocess.run(cap+carry+["/usr/bin/true"],cwd=fc,env=env,
                        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0,
         "enforced memory scope unavailable; refusing heavy uncapped checks")
    report["memory_cap_gib"]=9
    def run_phase(cmd, cwd, log, seconds):''')
    replace('''        with log.open("w") as fd:
            r = subprocess.run(["timeout","--kill-after=30s",str(seconds),*cmd],
                               cwd=cwd,env=env,stdout=fd,stderr=subprocess.STDOUT)
        return dict(returncode=r.returncode, seconds=round(time.monotonic()-start,3), sha256=sha(log))''', '''        heavy=cmd[0] in ("lean","leanchecker")
        stats=log.with_suffix(log.suffix+".resources")
        wrapped=(cap+carry+["/usr/bin/time","-v","-o",str(stats),*cmd]) if heavy else cmd
        with log.open("w") as fd:
            r=subprocess.run(["timeout","--kill-after=30s",str(seconds),*wrapped],
                             cwd=cwd,env=env,stdout=fd,stderr=subprocess.STDOUT)
        result=dict(returncode=r.returncode,seconds=round(time.monotonic()-start,3),sha256=sha(log))
        if stats.is_file():
            m=re.search(r"Maximum resident set size \\(kbytes\\):\\s*(\\d+)",stats.read_text(errors="replace"))
            if m: result["maxrss_kib"]=int(m.group(1))
            result["resources_sha256"]=sha(stats)
        if r.returncode:
            print("Check failed",cmd[0],log.name,"exit",r.returncode,flush=True)
        return result''')
    dst=here/"_generated_split_recovery.py"
    compile(s,str(dst),"exec")
    if dst.exists(): raise FileExistsError(dst)
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst)
        runpy.run_path(str(dst),run_name="__main__")
    finally:
        dst.unlink(missing_ok=True)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions required")
    main()
