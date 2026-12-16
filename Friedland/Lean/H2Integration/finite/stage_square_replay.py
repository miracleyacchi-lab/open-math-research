#!/usr/bin/env python3
"""Materialize a hash-audited, minimal square H2 replay cache.

Use the official V10 source receipt and exact archive replay report. No Lean
proof is compiled or modified. Six numerical shard receipts remain untouched;
all non-shard records are copied verbatim from the selected immutable archives.
A partial replay can be staged for a storage/compatibility test, but no final
Lean run is authorized unless every prerequisite is present and closed.
"""
import argparse,collections,hashlib,json,re,zipfile
from pathlib import Path
from audit_final_replay_inputs import filehash,imports,need,sha,ENDPOINTS

SOURCE_SHA="36d71a34313d3d8b994bbb860dfdaf56abe060456501278f602b82ceda3e81cc"
PINS={
 "number_sources.json":"73b64580bfd90232e36b4d92438b07444427d63c",
 "number_receipts.json":"96250eba86d399729b5772a42fe2bd942d57ce76",
 "combined.json":"ac8a420038bd634e832b2f9f2f66d9941b815c70",
 "seed_sources.json":"35c8688f96fd8bd2342b544700f6d56d19ed1cd0",
 "case_receipts.json":"4d62e679cab61c349ccd90d91018a211346c8e02"
}
def make_dir(p):
    p.mkdir(parents=True,exist_ok=False)
    return p

def ensure_digest(p,h):
    need(filehash(p)==h,f"archive digest mismatch: {p.name}")

def archive_path(folder,i):
    # Endpoint workflow uses numeric archive filenames; permit checkpoint_ prefix
    # for local replays of downloaded connector artifacts only.
    candidates=[p for p in [folder/f"{i}.zip",folder/f"checkpoint_{i}.zip"] if p.is_file()]
    need(len(candidates)==1,f"missing/ambiguous archive {i}")
    return candidates[0]

def record_files(z,prefix,n,row,deps,expected,dest):
    need(re.fullmatch(r"[A-Za-z0-9_]+",n) is not None,f"unsafe module name {n}")
    raw=z.read(prefix+".lean")
    need(sha(raw)==row["source"]==expected[n],f"source mismatch {n}")
    need(set(imports(raw))==set(deps),f"import mismatch {n}")
    need(row["lean"]["returncode"]==row["kernel"]["returncode"]==0,f"failed phase {n}")
    members={".lean":raw}
    for suffix,digest in ((".olean",row["olean"]),(".log",row["lean"]["sha256"]),(".kernel",row["kernel"]["sha256"])):
        b=z.read(prefix+suffix);need(sha(b)==digest,f"artifact mismatch {n}{suffix}");members[suffix]=b
    if "audit" in row:
        b=z.read(prefix+".audit");need(row["audit"]["returncode"]==0 and sha(b)==row["audit"]["sha256"],f"axiom audit mismatch {n}");members[".audit"]=b
    size=0
    for ext,b in members.items():
        p=dest/(n+ext)
        need(not p.exists(),f"duplicate staged module {p}")
        p.write_bytes(b);size+=len(b)
    return size

def stage(source,inv,replay,archives,out,*,partial=False):
    need(source["source_ready"] and source["finish_requested"] and not source["endpoint_kernel_accepted"],"source receipt not immutable preflight")
    expected=source["closure"]
    need(len(expected)==source["closure_count"]==15032 and len(source["case_modules"])==60 and ENDPOINTS<=expected.keys(),"wrong full V10 source")
    chosen=replay["chosen_artifact"]
    missing=set(replay["missing_modules"])
    need(set(chosen)==set(expected)-missing and len(chosen)==replay["dependency_hash_closed_modules"],"inconsistent replay report")
    need(replay["source_hash_matched_modules"]==len(chosen),"unclosed matching candidate detected")
    need(replay["source_closure_modules"]==len(expected) and ENDPOINTS<=missing,"wrong source/replay receipt")
    need(not replay["absent_artifacts"] and replay["present_archives"]==replay["candidate_archives"]==len(inv["artifacts"]),"missing archive in audit")
    if not partial:
        need(replay["status"]=="READY_FOR_ENDPOINT_REPLAY" and missing==ENDPOINTS and len(chosen)==15030,"refusing to stage incomplete final replay")
    else:
        need(replay["status"] in ("READY_FOR_ENDPOINT_REPLAY","NOT_READY"),"unknown replay status")
    artifacts={a["id"]:a for a in inv["artifacts"]}
    need(len(artifacts)==len(inv["artifacts"]) and set(chosen.values())<=artifacts.keys(),"unbound artifact ids")
    ordered=sorted(inv["artifacts"],key=lambda a:a["kind"]!="numerical_shard")
    shards=[a for a in ordered if a["kind"]=="numerical_shard"]
    need(len(shards)==6,"expected all six numeric shards")
    wanted=collections.defaultdict(set)
    for n,i in chosen.items():wanted[i].add(n)
    # A fresh staging directory prevents modifying any existing proof bytes.
    make_dir(out);cache=make_dir(out/"closure")
    folders={f:make_dir(cache/f) for f in ("project","numbers")}
    checked={};reused={};records={};offers=collections.defaultdict(list);shard_dirs=[];shard_ids=[];versions=set();shard_seen=set()
    written=0;extra_numeric=0
    for a in ordered:
        i=a["id"]
        if not wanted[i] and a["kind"]!="numerical_shard":continue
        p=archive_path(archives,i);ensure_digest(p,a["sha256"])
        with zipfile.ZipFile(p) as z:
            names=z.namelist();need(len(names)==len(set(names)),f"duplicate ZIP member {i}");names=set(names)
            r=json.loads(z.read("receipt.json"))
            need(r["fc"]==source["fc"] and r["flags"]==source["flags"],f"toolchain mismatch {i}")
            version=r["lean"];need("version 4.33.1," in version,"wrong Lean version");versions.add(version);need(len(versions)==1,"multiple Lean versions")
            if a["kind"]=="numerical_shard":
                need(r["pins"]==PINS and r["shards"]==6 and 0<=r["shard"]<6 and r["shard"] not in shard_seen and set(r["results"])<=set(r["selected"]),f"numeric shard identity {i}")
                shard_seen.add(r["shard"])
                folder=make_dir(out/f"shard-{i}");work=make_dir(folder/"work")
                (folder/"receipt.json").write_bytes(z.read("receipt.json"))
                shard_dirs.append(str(folder.resolve()));shard_ids.append(i)
                rows={**r["helpers"],**r["results"]}
                # Preserve intact original shard receipt and every offerable entry.
                # Same ordering as audit_final_replay_inputs and recovery driver.
                offered={n:v for n,v in rows.items() if v.get("passed") is True and v.get("source")==expected.get(n) and v.get("lean",{}).get("returncode")==v.get("kernel",{}).get("returncode")==0}
                need(wanted[i]<=offered.keys(),f"selected numeric module missing {i}")
                for n,v in offered.items():
                    deps={d:rows[d]["olean"] for d in v["imports"]}
                    written+=record_files(z,"work/"+n,n,v,deps,expected,work)
                    offers[n].append((deps,v["olean"],i))
                    if n in wanted[i]:
                        need(n not in records,f"duplicate selection {n}")
                        records[n]=(deps,v["olean"],i)
                    else:extra_numeric+=1
            else:
                need(r.get("source_ready") is True,f"bad closure receipt {i}")
                for n in sorted(wanted[i]):
                    fields=[f for f in ("checked","reused") if n in r[f]]
                    need(len(fields)==1,f"selected module absent/duplicate {i} {n}")
                    field=fields[0];row=r[field][n];deps=row["dependencies"]
                    need(r["closure"].get(n)==row["source"],f"unbound receipt {n}")
                    pref=[f for f in ("project","numbers") if f+"/"+n+".lean" in names]
                    need(len(pref)==1,f"source folder mismatch {n}")
                    written+=record_files(z,pref[0]+"/"+n,n,row,deps,expected,folders[pref[0]])
                    need(n not in records,f"duplicate selected record {n}")
                    records[n]=(deps,row["olean"],i)
                    offers[n].append((deps,row["olean"],i))
                    (checked if field=="checked" else reused)[n]=row
        if len(records)%1000<50:print("Staged selected",len(records),"of",len(chosen),flush=True)
    need(shard_seen==set(range(6)) and set(records)==set(chosen),"missing selected records")
    # Verify a second dependency closure using the exact bytes selected for staging.
    accepted={}
    for n in expected:
        if n not in chosen:continue
        deps,h,i=records[n]
        need(i==chosen[n] and all(accepted.get(d)==oh for d,oh in deps.items()),f"dependency choice mismatch {n}")
        accepted[n]=h
    # Simulate the original driver's exact cache offer order, including the
    # unchanged numerical shards. Refuse if it could pick a different object.
    simulated={};sim_choice={}
    for n in expected:
        for deps,h,i in offers[n]:
            if all(simulated.get(d)==oh for d,oh in deps.items()):
                simulated[n]=h;sim_choice[n]=i;break
    need(simulated==accepted and sim_choice==chosen,"staged cache would alter the original greedy dependency selection")
    receipt={"scope":"filtered exact replay cache; not a new Lean kernel verdict","fc":source["fc"],"flags":source["flags"],"lean":next(iter(versions)),"source_ready":True,"finish_requested":False,"endpoint_kernel_accepted":False,"closure":{n:expected[n] for n in expected if n in checked or n in reused},"checked":checked,"reused":reused}
    (cache/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    manifest={"status":"STAGED_PREREQUISITES" if missing==ENDPOINTS else "STAGED_PARTIAL_ONLY","selected_modules":len(accepted),"remaining_modules":len(missing),"selected_archives":len(set(chosen.values())),"numerical_shards":shard_ids,"extra_numeric_module_copies":extra_numeric,"materialized_bytes":written,"closure_checked":len(checked),"closure_reused":len(reused),"greedy_selection_matches":True,"compile_performed":False,"source_only_not_kernel_acceptance":True,"reuse_shard":shard_dirs,"reuse_closure":str(cache.resolve())}
    # Store actual selected hashes for final runtime cross-check after cache use.
    (out/"selected_olean_hashes.json").write_text(json.dumps(accepted,indent=2)+"\n")
    (out/"stage_receipt.json").write_text(json.dumps(manifest,indent=2)+"\n")
    return manifest

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-zip",type=Path,required=True)
    p.add_argument("--inventory",type=Path,required=True)
    p.add_argument("--replay-json",type=Path,required=True)
    p.add_argument("--archives",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--allow-partial-test",action="store_true")
    a=p.parse_args()
    inv=json.loads(a.inventory.read_bytes());ensure_digest(a.source_zip,SOURCE_SHA)
    need(inv["source_preflight"]["sha256"]==SOURCE_SHA,"inventory source pin mismatch")
    with zipfile.ZipFile(a.source_zip) as z:source=json.loads(z.read("source_receipt.json"))
    replay=json.loads(a.replay_json.read_bytes())
    result=stage(source,inv,replay,a.archives,a.output,partial=a.allow_partial_test)
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()
