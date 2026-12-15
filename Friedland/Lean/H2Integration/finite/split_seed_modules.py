"""Split an exact archived grouped proof at generated declaration boundaries.

Never alter a declaration or its statement. The only new text is module imports,
reopened namespace/section headers and the matching closing commands. A split
source is a new verification input, not a reused monolithic check.
"""
import re

def require(ok,msg):
    if not ok: raise ValueError(msg)

IMPORT=re.compile(r"(?m)^import (\w+)\n")
DECL=re.compile(r"(?m)^(?:def|theorem|abbrev|lemma) [A-Za-z_][A-Za-z_0-9']*\b")
# These archived generators use one namespace per section and public declarations.
NS=re.compile(r"(?m)^namespace ([A-Za-z_][\w.]*)\n")

def split_group(name, raw, case, *, max_declarations=8, max_bytes=150000):
    require(name.isidentifier() and max_declarations>0 and max_bytes>0,"invalid split settings")
    imports=IMPORT.findall(raw)
    head="".join("import "+m+"\n" for m in imports)
    require(raw.startswith(head) and len(imports)==len(set(imports)), "unexpected imports")
    rest=raw[len(head):]
    parts=rest.split("\nsection\n")
    require(parts[0]=="" and len(parts)>1,"unexpected section boundary")
    last=parts[-1]
    marker="\nend\n\nnamespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark\n"
    require(last.count(marker)==1,"unexpected endpoint boundary")
    body,endpoint=last.split(marker,1)
    parts[-1]=body+"\nend\n"
    endpoint="namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark\n"+endpoint
    require(endpoint.count("theorem verified_"+case+" : compactCheck ")==1,"wrong endpoint")
    # Reassemble the archived source before changing its module boundaries.
    reconstructed="".join("\nsection\n"+s for s in parts[1:])+ "\n"+endpoint
    require(reconstructed==rest,"section reconstruction changed bytes")
    output={}
    previous=None
    source_chunks=[]
    for sec,s in enumerate(parts[1:]):
        require(s.endswith("\nend\n"),"missing section closer")
        block=s[:-len("\nend\n")]
        ns=NS.search(block)
        require(ns is not None and ns.start()==0 and len(NS.findall(block))==1,"unexpected namespace")
        close="\nend "+ns.group(1)
        require(block.endswith(close),"wrong namespace closer")
        inner=block[:-len(close)]
        matches=list(DECL.finditer(inner))
        require(matches,"section has no declarations")
        prefix=inner[:matches[0].start()]
        require(all(not line.strip() or line.startswith(("namespace ","open ","set_option "))
                    for line in prefix.splitlines()),"unexpected section header")
        declarations=[inner[m.start():matches[i+1].start() if i+1<len(matches) else len(inner)]
                      for i,m in enumerate(matches)]
        require(prefix+"".join(declarations)+close==block,"declaration bytes changed")
        # A declaration includes its complete proof and any following print
        # commands. Large single declarations are never cut into pieces.
        groups=[];cur=[];size=0
        for d in declarations:
            n=len(d.encode())
            if cur and (len(cur)>=max_declarations or size+n>max_bytes):
                groups.append(cur);cur=[];size=0
            cur.append(d);size+=n
        if cur:groups.append(cur)
        require([d for g in groups for d in g]==declarations,"lost declaration")
        for i,g in enumerate(groups):
            module=f"{name}Part{sec}_{i}"
            deps=head+("import "+previous+"\n" if previous else "")
            output[module]=deps+"\nsection\n"+prefix+"".join(g).rstrip("\n")+close+"\nend\n"
            source_chunks.append((sec,i,module,len(g)))
            previous=module
    require(previous is not None,"empty split")
    output[name]="import "+previous+"\n\n"+endpoint
    return output,source_chunks
