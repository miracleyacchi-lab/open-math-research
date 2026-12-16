#!/usr/bin/env python3
"""Append verified delta receipts to the square-H2 recovery catalog, offline.

This does not run Lean, authorize a submission, or certify the final endpoint.
Older archive IDs and case statuses are preserved. The existing full replay
workflow must independently verify dependency closure before checking endpoints.
"""
import argparse
import copy
import json
import re
import zipfile
from collections import defaultdict
from pathlib import Path

from audit_final_replay_inputs import collect, filehash, need, sha

def read(p):
    return json.loads(p.read_text())

def pins_read(p):
    rows = [line.split("\t") for line in p.read_text().splitlines()]
    need(all(len(row) == 2 for row in rows), "bad pin TSV")
    pins = dict(rows)
    need(len(pins) == len(rows), "duplicate pin")
    need(all(re.fullmatch(r"[0-9a-f]{64}", h) for h in pins.values()), "bad pin SHA")
    return pins

def audit_delta(z, a, source):
    names = z.namelist()
    need(len(names) == len(set(names)), "duplicate ZIP members")
    members = set(names)
    r = json.loads(z.read("receipt.json"))
    f = json.loads(z.read("full_receipt.json"))
    for key in ("targets", "anchor", "fc", "flags", "lean", "source_ready",
                "closure", "closure_count", "case_modules", "cases", "checked",
                "failures", "blocked",
                "finish_requested", "endpoint_kernel_accepted", "memory_cap_gib"):
        need(r[key] == f[key], f"delta/full discrepancy: {key}")
    need(r["targets"] == [a["case"]] and r["anchor"] == source["anchor"],
         "incorrect target/anchor")
    need(r["source_ready"] and not r["finish_requested"] and
         not r["endpoint_kernel_accepted"], "not a selected case receipt")
    need(r["fc"] == source["fc"] and r["flags"] == source["flags"] and
         r["memory_cap_gib"] == 9, "unexpected checker settings")
    need(r["reused"] == {}, "expected fresh-only delta")
    need(not set(f["reused"]).intersection(f["checked"]), "overlapping fresh/reused")
    records = f["reused"] | f["checked"]
    closure = f["closure"]
    need(f["closure_count"] == len(closure) and all(
         source["closure"].get(n) == h for n, h in closure.items()),
         "receipt closure differs from exact final source pin")
    for n, v in records.items():
        need(closure.get(n) == v["source"], f"source mismatch {n}")
        need(v["lean"]["returncode"] == v["kernel"]["returncode"] == 0,
             f"nonzero exit {n}")
        if "audit" in v:
            need(v["audit"]["returncode"] == 0, f"failed axiom audit {n}")
        need(all(d in records and records[d]["olean"] == h
                  for d, h in v["dependencies"].items()), f"dependency mismatch {n}")
    # Same source/object/import/log checks as final exact replay.
    verified = defaultdict(list)
    collect(z, a, source["closure"], source, verified, set())
    need(set(verified) == set(r["checked"]), "fresh receipt not fully verified")
    maxrss = 0
    for n, v in r["checked"].items():
        pref = [f"{folder}/{n}" for folder in ("project", "numbers")
                if f"{folder}/{n}.lean" in members]
        need(len(pref) == 1, f"ambiguous source for {n}")
        for kind, suffix in (("lean", ".log"), ("kernel", ".kernel"), ("audit", ".audit")):
            if kind not in v:
                continue
            met = v[kind]
            maxrss = max(maxrss, met.get("maxrss_kib", 0))
            if "resources_sha256" in met:
                p = "resources/" + pref[0] + suffix + ".resources"
                need(sha(z.read(p)) == met["resources_sha256"], f"resource log mismatch {p}")
    for n, v in f["failures"].items():
        need(n not in records and closure.get(n) == v["source"], f"invalid failure {n}")
        need(all(d in records and records[d]["olean"] == h
                 for d, h in v["dependencies"].items()), f"failure dependency mismatch {n}")
        # Failures do not become accepted object candidates.
    need(not set(f["blocked"]).intersection(records), "blocked module recorded as accepted")
    case = a["case"]
    root = source["case_modules"][case]
    need(f["case_modules"] == {case: root} and f["cases"][case]["module"] == root,
         "wrong case root")
    accepted = f["cases"][case]["kernel_accepted"] is True
    need(r.get("case_kernel_accepted") == f.get("case_kernel_accepted"),
         "case acceptance disagreement between full/delta")
    if "case_kernel_accepted" in f:
        need(accepted == f["case_kernel_accepted"], "case acceptance disagreement")
    else:
        need(not accepted, "accepted case without explicit final case verdict")
    if accepted:
        need(set(records) == set(closure) and not f["failures"] and not f["blocked"],
             "accepted case with incomplete dependency closure")
        need(root in r["checked"] and "audit" in r["checked"][root],
             "accepted case requires freshly audited root")
    return ({n: v["source"] for n, v in r["checked"].items()},
            {"case": case, "artifact": a["id"], "checked": len(r["checked"]),
             "reused": len(f["reused"]), "closure_count": len(closure),
             "root": root, "accepted": accepted,
             "failed_modules": sorted(f["failures"]), "blocked_modules": sorted(f["blocked"]),
             "maxrss_gib": maxrss / 1048576})

def validate_inventory(inv):
    cases = inv["cases"]; ids = [a["id"] for a in inv["artifacts"]]
    need(len(cases) == len({c["case"] for c in cases}) == 61, "case count/identity")
    need(len(ids) == len(set(ids)) == inv["counts"]["artifact_candidates"],
         "artifact IDs/count mismatch")
    need(len({a["sha256"] for a in inv["artifacts"]}) == len(ids), "duplicate digest")
    n = sum(c["latest_status"] == "accepted_case" for c in cases)
    need(inv["counts"]["cases"] == 61 and inv["counts"]["accepted_cases"] == n and
         inv["counts"]["remaining_cases"] == 61-n, "case counts mismatch")
    need(all(set(c["candidate_artifacts"]) <= set(ids) for c in cases),
         "uncatalogued case artifact")

def register(inv, source, oldpins, entries, archive_dir, as_of, ledger):
    validate_inventory(inv)
    need(set(source["case_modules"]) | {source["anchor"]} ==
         {c["case"] for c in inv["cases"]}, "source/catalog case identity differs")
    need(all(source["closure"].get(n) == h for n,h in oldpins.items()),
         "old checked pin differs from exact source")
    out = copy.deepcopy(inv)
    pins = dict(oldpins)
    case_index = {c["case"]: c for c in out["cases"]}
    old_ids = {a["id"] for a in out["artifacts"]}
    old_digests = {a["sha256"] for a in out["artifacts"]}
    report = []
    for entry in entries:
        a = {k: entry[k] for k in ("id", "run", "case", "sha256")}
        a.update(kind="checkpoint", ledgers=[ledger])
        need(type(a["id"]) is int and type(a["run"]) is int and a["id"] > 0 and a["run"] > 0,
             "bad artifact/run identity")
        need(a["id"] not in old_ids and a["sha256"] not in old_digests,
             "duplicate artifact ID or digest")
        c = case_index[a["case"]]
        need(c["latest_status"] != "accepted_case", "do not alter already accepted case")
        p = archive_dir / f"checkpoint_{a['id']}.zip"
        need(filehash(p) == a["sha256"], f"artifact SHA256 mismatch: {a['id']}")
        with zipfile.ZipFile(p) as z:
            new, info = audit_delta(z, a, source)
        need(new, "empty delta: not a recovery candidate")
        for n, h in new.items():
            need(n not in pins or pins[n] == h, f"conflicting checked source pin {n}")
            pins[n] = h
        report.append(info)
        out["artifacts"].append(a)
        c["candidate_artifacts"].append(a["id"])
        if info["accepted"]:
            c["latest_status"] = "accepted_case"
        old_ids.add(a["id"]); old_digests.add(a["sha256"])
    accepted = sum(c["latest_status"] == "accepted_case" for c in out["cases"])
    out["counts"].update(accepted_cases=accepted, remaining_cases=61-accepted,
                         artifact_candidates=len(out["artifacts"]))
    out["as_of"] = as_of
    out["notice"] = (f"Artifact provenance catalog; {accepted}/61 individually accepted case receipts. "
                     "Exact dependency-hash replay and endpoint kernel checks remain required.")
    validate_inventory(out)
    return out, pins, report

def final_pin(inv, inv_file):
    validate_inventory(inv)
    need(inv["counts"]["accepted_cases"] == 61, "NOT_READY: incomplete case catalog")
    need(re.fullmatch(r"square_checkpoint_inventory_\d{8}_\d{4}JST\.json",
                       inv_file.name), "wrong final inventory filename")
    need(read(inv_file) == inv, "inventory file differs from validated catalog")
    # This only enables the independent full replay gate, not a kernel verdict.
    return {"schema": "square-h2-final-replay/v1", "inventory_file": inv_file.name,
            "inventory_sha256": filehash(inv_file)}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("inventory", "source-zip", "old-pins", "entries", "archives", "output"):
        p.add_argument("--"+k, type=Path, required=True)
    p.add_argument("--inventory-sha", required=True)
    p.add_argument("--old-pins-sha", required=True)
    p.add_argument("--as-of", required=True)
    p.add_argument("--ledger", required=True)
    a = p.parse_args()
    need(filehash(a.inventory) == a.inventory_sha, "input catalog SHA256 mismatch")
    inv = read(a.inventory)
    need(filehash(a.source_zip) == inv["source_preflight"]["sha256"], "source ZIP mismatch")
    with zipfile.ZipFile(a.source_zip) as z:
        source = json.loads(z.read("source_receipt.json"))
    need(source["source_ready"] and source["finish_requested"] and
         not source["endpoint_kernel_accepted"] and len(source["closure"]) == 15032,
         "not the exact V10 source-only closure")
    need(filehash(a.old_pins) == a.old_pins_sha, "input source-pin TSV SHA256 mismatch")
    need(re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\+09:00", a.as_of),
         "expected JST timestamp")
    old = pins_read(a.old_pins)
    out, pins, report = register(inv, source, old, read(a.entries), a.archives, a.as_of, a.ledger)
    a.output.mkdir(parents=True, exist_ok=False)
    stamp = a.as_of[:16].replace("-", "").replace("T", "_").replace(":", "")
    path = a.output / f"square_checkpoint_inventory_{stamp}JST.json"
    path.write_text(json.dumps(out, indent=2)+"\n")
    for name, data in (("frontier_checked_source_pins.tsv", pins),
                       ("frontier_source_delta.tsv", {n:h for n,h in pins.items() if n not in old})):
        (a.output/name).write_text("".join(f"{n}\t{h}\n" for n,h in sorted(data.items())))
    (a.output/"registration.json").write_text(json.dumps(report, indent=2)+"\n")
    if out["counts"]["accepted_cases"] == 61:
        # The caller publishes this only after review; workflow repeats audit.
        (a.output/"square_final_replay_pins.json").write_text(json.dumps(final_pin(out,path),indent=2)+"\n")
    print(json.dumps({"counts": out["counts"], "delta_pins": len(pins)-len(old),
                      "final_pin_generated": out["counts"]["accepted_cases"] == 61,
                      "receipts": report}, indent=2))

if __name__ == "__main__":
    main()
