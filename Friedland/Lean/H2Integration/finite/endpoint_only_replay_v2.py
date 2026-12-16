#!/usr/bin/env python3
"""Run the original V10 final recovery only against a successful exact replay audit.

V2 changes only receipt flush cadence for reused immutable prerequisites.
Every newly checked endpoint is still saved immediately.

Proof declarations, source generation, numerical pins, cache validation, Lean flags,
axiom audit and kernel checker are unmodified. The only permitted fresh builds
are the two archived endpoints. Missing prerequisites cause immediate failure.
"""
import argparse,hashlib,json,runpy,sys,zipfile
from pathlib import Path
from oom_interval_recovery_v10 import adapted_driver
from audit_final_replay_inputs import filehash

V10_SHA="2edbb64bd381dbd9c11f6cd322e3afdd3c925338489dc4314e90ca7e0ba6b85c"
SOURCE_ZIP_SHA="36d71a34313d3d8b994bbb860dfdaf56abe060456501278f602b82ceda3e81cc"
ENDPOINTS={"SquareAssembly","ReviewSquare"}

def guarded_driver(here, source_sha):
    assert filehash(here/"oom_interval_recovery_v10.py")==V10_SHA
    s=adapted_driver(here)
    def replace(old,new):
        nonlocal s
        assert s.count(old)==1,old
        s=s.replace(old,new)
    # This modifies the Python generator, not any Lean proof source.
    anchor="    dst=here/"
    assert s.count(anchor)==1
    idx=s.index(anchor)
    guard_lines=[
        (
          '    report["case_modules"] = names',
          '    report["case_modules"] = names\n'
          '    need(a.finish and a.check, "endpoint-only replay requires --finish --check")\n'
          '    import os as _guard_os\n'
          '    _expected_path=Path(_guard_os.environ["H2_REPLAY_SOURCE_RECEIPT"])\n'
          f'    need(sha(_expected_path)=={source_sha!r}, "source receipt digest mismatch")\n'
          '    _pinned=load(_expected_path)\n'
          '    need(report["closure"]==_pinned["closure"] and report["case_modules"]==_pinned["case_modules"], "unexpected final closure")\n'
          '    need(report["fc"]==_pinned["fc"] and report["flags"]==_pinned["flags"], "toolchain mismatch")'
        ),
        ('            report["blocked"][n] = bad',
         '            need(False, "endpoint replay blocked by an unverified prerequisite: "+n)\n'
         '            report["blocked"][n] = bad'),
        ('            print("Build",n,flush=True)',
         '            need(n in {"SquareAssembly","ReviewSquare"}, "refusing to rebuild already accepted prerequisite: "+n)\n'
         '            print("Build",n,flush=True)'),
    ]
    # Rewriting a growing 15k-module JSON after every cache hit is avoidable
    # quadratic I/O. Flush every 128 reused entries and immediately for any
    # fresh endpoint, and preserve the original final unconditional save.
    guard_lines.append((
        '        save(receipt, report)\n    accepted=set(report["checked"])|set(report["reused"])',
        '        if n in {"SquareAssembly","ReviewSquare"} or len(report["reused"]) % 128 == 0:\n'
        '            save(receipt, report)\n    accepted=set(report["checked"])|set(report["reused"])'
    ))
    inserts="".join(f"    replace({a!r}, {b!r})\n" for a,b in guard_lines)
    s=s[:idx]+inserts+s[idx:]
    # Change only the scratch generator name so this never clobbers another process.
    replace('_generated_split_recovery.py','_generated_endpoint_only_v2.py')
    compile(s,"endpoint-only-adapter","exec")
    return s,guard_lines

def read_gate(source_zip, audit_json, audit_sha):
    assert filehash(source_zip)==SOURCE_ZIP_SHA,"source preflight ZIP digest"
    assert filehash(audit_json)==audit_sha,"replay report digest"
    with zipfile.ZipFile(source_zip) as z:
        raw=z.read("source_receipt.json")
    source=json.loads(raw)
    report=json.loads(audit_json.read_bytes())
    assert source["source_ready"] and source["finish_requested"] and not source["endpoint_kernel_accepted"]
    assert len(source["closure"])==15032 and len(source["case_modules"])==60
    assert report["status"]=="READY_FOR_ENDPOINT_REPLAY","full replay is not ready"
    assert not report["absent_artifacts"] and report["present_archives"]==report["candidate_archives"]
    assert report["source_closure_modules"]==len(source["closure"])
    assert set(report["missing_modules"])==ENDPOINTS
    assert set(report["chosen_artifact"])==set(source["closure"])-ENDPOINTS
    assert report["dependency_hash_closed_modules"]==15030
    return raw

def main():
    assert __debug__
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-zip",type=Path,required=True)
    p.add_argument("--audit-json",type=Path,required=True)
    p.add_argument("--audit-sha",required=True)
    p.add_argument("--gate-only",action="store_true")
    a,rest=p.parse_known_args()
    raw=read_gate(a.source_zip,a.audit_json,a.audit_sha)
    if a.gate_only:
        assert not rest
        print("Endpoint-only replay gate PASS; no fresh Lean verification performed.")
        return
    assert "--finish" in rest and "--check" in rest and "--case" not in rest
    import os,tempfile
    sys.setrecursionlimit(max(sys.getrecursionlimit(),20000))
    here=Path(__file__).resolve().parent
    s,_=guarded_driver(here,hashlib.sha256(raw).hexdigest())
    with tempfile.TemporaryDirectory(prefix="h2-endpoint-source-") as tmp:
        receipt=Path(tmp)/"source_receipt.json";receipt.write_bytes(raw)
        os.environ["H2_REPLAY_SOURCE_RECEIPT"]=str(receipt)
        dst=here/"_endpoint_only_adapter_v2.py"
        assert not dst.exists()
        dst.write_text(s)
        try:
            sys.argv=[str(dst),*rest]
            runpy.run_path(str(dst),run_name="__main__")
        finally:
            dst.unlink(missing_ok=True)
if __name__=="__main__":main()
