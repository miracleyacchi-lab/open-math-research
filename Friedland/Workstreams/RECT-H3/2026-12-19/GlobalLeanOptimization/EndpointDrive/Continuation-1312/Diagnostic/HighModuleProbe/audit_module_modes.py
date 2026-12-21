import contextlib, io, json
from pathlib import Path

src = Path("h3-publish-1248/Diagnostic/High/actual_import_delta.py")
ns = {"__name__":"__main__", "__file__":str(src)}
class Sink(io.TextIOBase):
    def write(self,s): return len(s)
with contextlib.redirect_stdout(Sink()): exec(compile(src.read_text(),str(src),"exec"),ns)

def source_mode(name):
    f=ns["sourceFor"](name)
    if f is None: return "unknown"
    open_comments=0
    for z in ns["tok"].finditer(f.read_text(errors="replace")):
        w=z.group()
        if w=="-/": open_comments-=1
        elif w=="/-": open_comments+=1
        elif open_comments or w.startswith("--"): continue
        else: return "module" if w=="module" else "legacy"
    return "unknown"
sources={}
latest,supply=ns["latest"],ns["supply"]
for name,group in [("official",latest),("supplier",supply),("union",latest|supply),
                   ("common",latest&supply),("official_only",latest-supply),("supplier_only",supply-latest)]:
    modes={k:[] for k in ("legacy","module","unknown")}
    for m in group: modes[source_mode(m)].append(m)
    sources[name]={"total":len(group),**{k:len(v) for k,v in modes.items()}}
    sources[name]["legacy_local_examples"]=sorted(x for x in modes["legacy"] if "." not in x)[:12]
result={"method":"source header census of pinned old source-DAG resolver (not artifact memory measurement)",
        "roots":{n:source_mode(n) for n in ("OfficialAfterA17FifthD9AndD71104","Case3aValidMinimum0925Relink1159")},
        "source_modes":sources}
print(json.dumps(result,indent=2))
