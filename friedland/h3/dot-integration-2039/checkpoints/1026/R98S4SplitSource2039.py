#!/usr/bin/env python3
"""Split actual emitted receiver Lean source into immutable ordered stages, source only."""
import argparse,hashlib,json,re
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("input",type=Path)
p.add_argument("expected_sha")
p.add_argument("out",type=Path)
p.add_argument("prefix",help="e.g. FAR98S4G00PackedV2Split")
p.add_argument("--dry",action="store_true")
args=p.parse_args()
raw=args.input.read_bytes(); assert hashlib.sha256(raw).hexdigest()==args.expected_sha
s=raw.decode("utf-8")
ns=re.search(r"(?m)^namespace ([A-Za-z0-9_.]+)$",s).group(1)
closing=f"end {ns}\n"
assert s.endswith(closing)
start=s.index("def PRowData")
head=s[:start]
assert head.count(f"namespace {ns}\n")==1 and "\ndef " not in head
markers=["def ORowData","def ContractFlat","def MixRowData","def SliceData","def JBlockRowData"]
for q in markers: assert len(re.findall(r"(?m)^"+re.escape(q)+r"(?:\b| )",s))==1,q
cuts=[start]+[s.index(q)for q in markers]+[len(s)-len(closing)]
assert cuts==sorted(cuts) and all(cuts[j]<cuts[j+1]for j in range(len(cuts)-1))
original_import=head.splitlines()[0]
assert original_import.startswith("import FAR98S4PackedCommon")
files={};manifest={}
def add(name,text):
    b=text.encode("utf-8")
    files[name+".lean"]=b
    return {"name":name,"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def types(body):
    """Exact statement examples from source theorem signatures, no numerical reproof."""
    # Generated theorem names and explicit binder headers only, no := in types.
    out=[]
    for m in re.finditer(r"(?m)^theorem ([A-Za-z0-9_]+)",body):
        name=m.group(1)
        end=body.index(":=",m.end())
        tail=body[m.end():end].rstrip()
        # Include all theorem headers except row-check PartN shards. Those already
        # receive strict+K inside the predecessor object and exact combined theorem
        # endpoints are audited; individual shard headers remain in frozen source.
        if re.search(r"Part\d+$",name):continue
        if tail.lstrip().startswith(":"):
            out.append("example"+tail+" := @"+name+"\n")
        else:
            # All emitted explicit theorem binders use (var:Fin ...).
            # Find binder list before top-level colon, respecting nested parentheses.
            nesting=0;stop=None
            for i,ch in enumerate(tail):
                if ch=="(":nesting+=1
                elif ch==")":nesting-=1
                elif ch==":" and nesting==0:stop=i;break
            assert stop is not None and nesting==0,(name,tail)
            binds=tail[:stop]
            vs=re.findall(r"\(([A-Za-z0-9_]+)\s*:",binds)
            assert vs,(name,tail)
            out.append("example"+tail+" := @"+name+" "+" ".join(vs)+"\n")
        out.append("#print axioms "+name+"\n")
    return "".join(out)
records=[]
prev=None
for j,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
    mod=args.prefix+chr(65+j)+"_2039"
    stagehead=head if prev is None else head.replace(original_import,"import "+prev,1)
    body=s[lo:hi]
    stage=stagehead+body+closing
    a0=add(mod,stage)
    th=head.replace(original_import,"import "+mod,1)
    typed=th+types(body)+closing
    a1=add(mod+"Type",typed)
    records.append({"stage":j,"original_body_sha256":hashlib.sha256(body.encode()).hexdigest(),
      "original_body_bytes":len(body.encode()),"theorem_count":len(re.findall(r"(?m)^theorem ",body)),
      "audited_endpoint_count":len(re.findall(r"(?m)^example",types(body))),"source":a0,"type_source":a1,
      "previous":prev or original_import.split()[1]})
    prev=mod
assert "".join(s[cuts[j]:cuts[j+1]]for j in range(len(cuts)-1))==s[start:len(s)-len(closing)]
out={"input":str(args.input),"input_sha256":args.expected_sha,"namespace":ns,"markers":markers,"modules":records}
jbytes=json.dumps(out,indent=2,sort_keys=True).encode()+b"\n"
if not args.dry:
    args.out.mkdir(parents=True,exist_ok=False)
    for name,b in files.items():(args.out/name).write_bytes(b)
    (args.out/"SPLIT-MANIFEST.json").write_bytes(jbytes)
print(json.dumps({"manifest_sha256":hashlib.sha256(jbytes).hexdigest(),**out},indent=2,sort_keys=True))
