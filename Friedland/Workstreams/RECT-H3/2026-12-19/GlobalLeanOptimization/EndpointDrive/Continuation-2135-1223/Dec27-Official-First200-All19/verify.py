"""Cold readback verifier. In a NEW DIRECTORY unpack this archive. Invoke
H3_PINNED_PATH=<v395 SHA-pinned physical parent paths> python verify.py
under the shared heavy lock; preinstall pinned Lean4.33.1 in PATH. Set
H3_DONOR_ARCHIVES=directory to optionally redo selection/ordinary strict build."""
from pathlib import Path
import os,sys,subprocess,json,tarfile,hashlib
d=Path(__file__).resolve().parent
sha=lambda p:hashlib.file_digest(p.open("rb"),"sha256").hexdigest()
for line in (d/"SHA256SUMS").read_text().splitlines():
 h,n=line.split("  ",1);assert sha(d/n)==h,n
j=json.load((d/"provenance.json").open());r=os.environ["H3_PINNED_PATH"];official=j["old_root"]
assert any((Path(p)/(official+".olean")).is_file() and sha(Path(p)/(official+".olean"))==j["old_root_sha256"] for p in r.split(":"))
e={**os.environ,"LEAN_PATH":str(d)+":"+r,"LEAN_KERNEL_PATH":str(d)+":"+r,"H3_VERIFIED_REAL_PROVIDERS":r};v=j["selected_stock"];g=j["official_module"];gen="DiagnosticHighCanonicalSelectionMissingScanOnlyDec26"
def check(*c):subprocess.run(c,env=e,cwd=d,check=True)
if "H3_DONOR_ARCHIVES" in e:
 root=Path(e["H3_DONOR_ARCHIVES"]);tmp=d/"raw";tmp.mkdir(exist_ok=True);rows=[]
 for a,rec in j["archives"].items():assert sha(root/a)==rec["sha256"],a
 for q in j["donors"]:
  with tarfile.open(root/q["archive"])as t:(tmp/(q["module"]+".olean")).write_bytes(t.extractfile(q["object_member"]).read())
  p=tmp/(q["module"]+".olean");assert sha(p)==q["object_sha256"];rows.append(q["module"]+"\t"+str(p))
 (d/"donors5").write_text("\n".join(rows)+"\n")
 check("lean","-j1","-M5500","-DwarningAsError=true","-o",gen+".olean",gen+".lean")
 for mode,file in [("scan","fresh-plan.tsv"),("check",v+".olean")]:
  check("lean","-j1","-M5500","-DwarningAsError=true","--run",gen+".lean",mode,"parents","donors5","roots",v,file)
  if mode=="scan":assert not (d/"fresh-plan.tsv.missing").read_text().strip()
 check("lean","-j1","-M5500","-DwarningAsError=true","-o",g+".olean",g+".lean")
check("lean","-j1","-M5500","-DwarningAsError=true","AuditOfficialFirst200Dec27.lean")
for m in [v,g]:check("leanchecker","-v",m)
