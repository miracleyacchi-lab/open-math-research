#!/usr/bin/env python3
"""Collect ACTUAL accepted stages only; never publish or modify root."""
from pathlib import Path as P
import hashlib,json,tarfile,shutil,sys,os,re
runid=os.environ["GITHUB_RUN_ID"];rt=P(os.environ["RUNNER_TEMP"])
src=rt/f"lower13-native-immutable-inputs-{runid}"
w=rt/f"lower13-native-new-proofs-{runid}"
delivery=rt/f"lower13-actual-historical-e30-physical-logs-{runid}"
dest=rt/"lower13-actual-accepted-return";diag=rt/"lower13-actual-diagnostics-return"
dest.mkdir(exist_ok=False);diag.mkdir(exist_ok=False)
H=lambda p:hashlib.file_digest(p.open("rb"),"sha256").hexdigest()
sha=lambda b:hashlib.sha256(b).hexdigest()
T="ActualExactOriginal705NativeScalarArgumentReceiptsAboveThirteenDec29"
K="ActualOriginalScreen705AtLeastThirteenKernelConsumersDec29"
G="GenerateOriginalScreen705AtLeastThirteenFromExactSamePhysicalProofTermsDec29"
std={"propext","Classical.choice","Quot.sound"}
prefix="RectangularH3.Upper.Ridge.Original705AtLeastThirteenDec29."
B="e30a5a4f4f41d93d23b8ab875994fbd529eb9fe84f804b988e6629b4efa76898"
def copy(srcp,dst):
 assert srcp.is_file() and not srcp.is_symlink()
 dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(srcp,dst);assert H(dst)==H(srcp)
def ledger(d, p):
 rows={}
 for line in p.read_text().splitlines():
  s,n=line.split("  ",1);assert re.fullmatch("[0-9a-f]{64}",s) and P(n).name==n and n not in rows
  f=d/n;assert f.is_file() and H(f)==s;rows[n]=s
 return rows
def safe_k(p,m):
 s=p.read_text();assert f"replaying {m}" in s.splitlines() and not re.search(r"sorryAx|Lean.ofReduceBool|error:|panic:|memory exception",s,re.I)
def metric(p):
 s=p.read_text().strip()
 assert re.search(r" exit=0$",s),s
 return s
def stage(m, count, parent):
 receipt=w/(m+".acceptance.log");check=w/(m+".SHA256SUMS")
 if not receipt.is_file() or not check.is_file():return None
 rows=ledger(w,check);a=(w/("Audit"+m+".lean")).read_text();s=(w/(m+".type-axioms.log")).read_text()
 wanted={prefix+n for n in re.findall(r"^#check @(\w+)$",a,re.M)}
 aa=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
 assert len(wanted)==count and len(aa)==count and {n for n,_ in aa}==wanted
 assert all(not(set(ax.replace(","," ").split())-std)for _,ax in aa) and "sorryAx" not in s and "error:"not in s
 safe_k(w/(m+".kernel.log"),m)
 phases=["strict","type","kernel"]if m==T else["generator","type","kernel"]
 metrics={p:metric(w/(m+"."+p+".metrics")) for p in phases}
 if m==K:
  assert parent is not None
  g=(w/(m+".generator.log")).read_text()
  assert sum(l.startswith("ACTUAL_EXACT_WEAKER13_ORIGINAL_SCALAR_ARGUMENT ")for l in g.splitlines())==11
  assert sum(l.startswith("ACTUAL_ORIGINAL_GEOMETRY_BODY_INVERSE_EXACT ")for l in g.splitlines())==3
  assert "ACTUAL_EXACT_LOWER13_SCREEN705_KERNEL_GENERATED_14_NEW_DECLARATIONS_11_TYPED_SCALAR_AND_3_TOP" in g
 else:
  assert "error:"not in(w/(m+".strict.log")).read_text()
 parent_receipt=json.loads((w/"ACTUAL-LOWER13-ACCEPTED-ONLY-SHAREDAB-PARENT-RECEIPT.json").read_text())
 assert parent_receipt["actual_historical_native_parent_sha256"]==B and parent_receipt["actual_original_contiguous_prefix"]==6 and parent_receipt["actual_shared_accepted_groups"]==2
 out=dest/("native11" if m==T else "kernel14")
 out.mkdir()
 for n in rows:copy(w/n,out/n)
 copy(check,out/check.name)
 for ext in (".olean.private",".olean.server",".ir",".ir.sig",".ilean"):
  f=w/(m+ext)
  if f.is_file():copy(f,out/f.name)
 # Exact original consumed sources and immutable source-only evidence. Inputs have
 # independently archived hashes; no copies of the entire cold dependency tree.
 variant=src/"lower13-native-variant"
 for n in ("EXACT-OLD14-TO-ACTUAL-U4-ACCEPTED-NATIVE-OWNER-MAP.json","ACTUAL-OLD14-SELECTED-NATIVE-FULLCI.log","SOURCE-ONLY-CHANGES-AND-EXACT-INVERSE-RECEIPT.json","run-lower13-on-exact-actual-U4-prefix6-sharedAB-no-old-proof.sh","SHA256SUMS"):
  copy(variant/n,out/"source-variant"/n)
 for n in ("actual-historical-e30-manifest.json",):
  copy(src/n,out/"source-pins"/n)
 for n,pdir in (("pure8-actual",src/"lower13-pure8-actual-load-only"),("original-two-raw-donors",src/"lower13-held-original-raw2"),("prior-prefix6-sharedAB",src/"lower13-accepted-U4-prefix6-sharedAB-source")):
  copy(pdir/"SHA256SUMS",out/"source-pins"/(n+".SHA256SUMS"))
 for n in ("ACTUAL-LOWER13-ACCEPTED-ONLY-SHAREDAB-PARENT-RECEIPT.json","native-variant-source-byte-check.log","pure8-already-actual-byte-check.log","original-twobody-donors-byte-check.log","lean.version","restore-prefix003.log","restore-prefix006.log","restore-sharedAB.log"):
  copy(w/n,out/"restore"/n)
 copy(src/"lower13-pure8-actual-load-only"/"ACTUAL-PURE8-RECEIPT.json",out/"source-pins"/"ACTUAL-PURE8-RECEIPT.json")
 for n in ("ACTUAL-SQUARE-POLY-COLD25-RESTORE-RECEIPT.json","ACTUAL-SQUARE-POLY-FINAL-ACCEPTED-RECEIPT.json","ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json","ACTUAL-CURRENT-NATIVE-LLL-R4T-FRESH-RAW-RESTORE-RECEIPT.json","actual-runtime-sha.log","lower13-cold-base-ready.log"):
  copy(delivery/n,out/"restore"/n)
 if m==K:
  patch=src/"lower13-R2-entrypoint-only"
  r3=src/"lower13-R3-observed-raw-numeral-only"
  assert H(r3/(G+".lean"))=="d778a16c17dba8a764313433b79ebec1a1e76fd348c626422b4231d0ccfb3695"
  copy(r3/(G+".lean"),out/(G+".lean"))
  copy(patch/(G+".lean"),out/"original-R2"/(G+".lean"))
  for n in ("R3-EXACT-RAW-NUMERAL-GUARDED-INVERSE-SOURCE-ONLY.json","R3-EXACT-SOURCE-ONLY-OBSERVED-GUARD-DIFF.txt","ActualLower13R3ExactRawLiteralGuardRoundtripMetadataOnlyDec29.lean","ACTUAL-R3-EXACT-17-RAW-GUARD-ROUNDTRIP-METADATA-ONLY.log","ACTUAL-R3-EXACT-17-RAW-GUARD-ROUNDTRIP-METADATA-ONLY.metrics.json","InspectOriginal705PinnedHaNumeralRepresentationMetadataOnlyDec29.lean","ACTUAL-ORIGINAL-HA-NUMERAL-EXPR-METADATA-ONLY.log","ACTUAL-ORIGINAL-HA-NUMERAL-EXPR-METADATA-ONLY.metrics.json","run-lower13-R3-observed-exact-raw-numeral-wrapper11-load-only.sh","SHA256SUMS"):
   copy(r3/n,out/"R3-observed-raw-numeral-only"/n)
  copy(variant/(G+".lean"),out/"original-pre-R2"/(G+".lean"))
  for n in ("R2-EXACT-OBSERVED-ROOT-MAIN-ONLY-PATCH.json","run-lower13-R2-root-entrypoint-only-on-exact-wrapper11-load-only.sh","SHA256SUMS"):
   copy(patch/n,out/"R2-entrypoint-only"/n)
  for n in ("PRIOR-ACTUAL-WRAPPER11-ACCEPTED-RECEIPT-LOAD-ONLY.json","PRIOR-ACTUAL-WRAPPER11-EXACT-PROOF-LEDGER-LOAD-ONLY.txt","PRIOR-ACTUAL-WRAPPER11-LOAD-ONLY.log"):
   copy(w/n,out/"restore"/n)
  copy(variant/("Audit"+K+".top3.original.lean"),out/("Audit"+K+".top3.original.lean"))
 rec={"status":"Actual accepted new proof unit; not an official root or whole-input closure","module":m,"exact_count":count,"native_wrapper11":m==T,"kernel_generated_14_only":m==K,"R3_observed_raw_numeral_only":m==K,"new_geometric_consumer_count":3 if m==K else 0,"actual_independent_K_exit0":True,"exact_types_std3_verified":True,"actual_original_fullCI_and_inverse_geometry_top3":m==K,"raw_sha":H(w/(m+".olean")),"raw_bytes":(w/(m+".olean")).stat().st_size,"actual_prior_native_e30_raw_sha":B,"pure8_load_only":True,"prior_native_prefix6_sharedAB_load_only":True,"previous_wrapper_raw_sha":None if parent is None else parent["raw_sha"],"source_input_immutable":{"variant_and_original_body_donors_git":"144a4f3c24b5a69878760f84976387239c1ef8fb","pure8_actual_git":"3e218c5ce0bbade93571754145145abf4ca2466a","prior_U4_restore_pack_git":"abdde9502751b50b1b5a6764fdded7d923bdf828","actual_wrapper11_load_only_git":"26bc2c17ba52b5140f60e9fddfb911c88a08cf44"},"source_hashes":{"variant_sha":"3d07216bc81c33dcb9f12bc3a01e1a4f02357afeafd83e92df4486c43cddd0a8","original_body_donors_sha":"243874c45cb94e883867fba67f8fcab0c99aeb9e447943a0c9aee8ac6d9b7605","pure8_actual_sha":"b82f8fe07deff150c6afa43eba3af55c6ba148969279b537c6186c6a04ccde17","prior_U4_restore_pack_sha":"8233d2527de21ee992232e0194ada4d403b75778ae7bbf0af6ecc3a7d9f19cf0","actual_wrapper11_load_only_archive_sha":"770a323ff7b0d097c5571425f1d9fac3b5cdb07c34c06904530171b8fa6606fb","R2_entrypoint_source_pack_sha":"f273926db4c606ab6fec76cd7e9400ac8e3d5b27525a1325d6e624932ac77ea4","R3_observed_raw_numeral_source_pack_sha":"3829b66cacb38575df1671fc1c09d36680323228ce4ce5809006664b8ce6bef5"},"metrics":metrics,"actual_standard_axioms":sorted({z for _,ax in aa for z in ax.replace(","," ").split()}),"exact_theorems":sorted(wanted),"whole_FA_FB_closed":False,"root_changed":False}
 (out/"ACTUAL-ACCEPTED-RECEIPT.json").write_text(json.dumps(rec,indent=2)+"\n")
 files=sorted(p for p in out.rglob("*")if p.is_file())
 (out/"SHA256SUMS").write_text("".join(f"{H(p)}  {p.relative_to(out)}\n" for p in files))
 archive=dest/f"H3-Actual-Original-Screen705-Lower13-{m}-Dec29.tar.xz"
 with tarfile.open(archive,"w:xz")as t:
  for f in sorted(p for p in out.rglob("*")if p.is_file()):t.add(f,arcname=str(f.relative_to(out)),recursive=False)
 with tarfile.open(archive,"r:xz")as t:
  assert len(t.getmembers())==len(files)+1
  assert all(sha(t.extractfile(str(p.relative_to(out))).read())==H(p) for p in files)
 rec["archive"]=archive.name;rec["archive_sha"]=H(archive);rec["archive_bytes"]=archive.stat().st_size;rec["archive_members"]=len(files)+1
 print("ACTUAL_ACCEPTED_LOWER13_UNIT",m,count,rec["raw_sha"],rec["archive_sha"],flush=True)
 return rec
# Always preserve exact diagnostic files, including failed stage object only explicitly
# UNACCEPTED until all named receipts pass. No secrets or whole cold object tree.
for q in (w,delivery):
 if q.is_dir():
  for f in q.iterdir():
   if f.is_file() and (f.suffix in {".log",".metrics",".json",".olean",".lean",".version",".txt"} or f.name.endswith("SHA256SUMS")):
    if f.stat().st_size<=20*1024*1024:copy(f,diag/q.name/f.name)
outer=rt/"lower13-native-math.outer.log"
if outer.is_file():copy(outer,diag/outer.name)
accepted=[];errors=[]
prior=None
pm=src/"lower13-actual-wrapper11-load-only"/"ACTUAL-ACCEPTED-RECEIPT.json"
if pm.is_file():
 try:
  assert H(pm)=="1a6293479e38f2107a5e41c6538bf7a612106fbe878a67ed7cbc773a6d528f39"
  p=json.loads(pm.read_text())
  raw=pm.parent/(T+".olean")
  assert p["module"]==T and p["exact_count"]==11 and p["native_wrapper11"] and p["actual_independent_K_exit0"] and p["exact_types_std3_verified"]
  assert H(raw)==p["raw_sha"]=="f8031cec1b8ebb3c93d9c3e2ecc2ae370f9617701d7bb3e75ac21ff3a1407554"
  assert set(p["actual_standard_axioms"])==std
  prior=p
 except (AssertionError,OSError,KeyError,ValueError) as e:
  errors.append({"module":T,"status":"prior wrapper load-only guard failure","error":repr(e)})
# Never enumerate actual previously accepted wrapper11 again as new proof.
for m,num in ((K,14),):
 try:
  r=stage(m,num,prior)
  if r:accepted.append(r)
 except (AssertionError,OSError,KeyError,ValueError) as e:
  errors.append({"module":m,"error":repr(e)})
  print("UNACCEPTED_LOWER13_COLLECTOR_VALIDATION",m,repr(e),flush=True)
  # A partially copied directory is never returned as acceptance.
  od=dest/("native11" if m==T else "kernel14")
  if od.exists():shutil.rmtree(od)
  for f in dest.glob(f"H3-Actual-Original-Screen705-Lower13-{m}-Dec29.tar.xz"):
   f.unlink()
( diag/"DIAGNOSTIC-STATUS.json").write_text(json.dumps({"status":"diagnostic-only; no proof acceptance inferred","errors":errors,"accepted_units":[r["module"]for r in accepted]},indent=2)+"\n")
for p in tuple(dest.iterdir()):
 if p.is_dir():shutil.rmtree(p)
if accepted:
 (dest/"RETURN-READY.json").write_text(json.dumps({"status":"actual independently accepted units only; no root","actual_stages":accepted},indent=2)+"\n")
with open(os.environ["GITHUB_OUTPUT"],"a")as f:f.write(f"ready={1 if accepted else 0}\n")
