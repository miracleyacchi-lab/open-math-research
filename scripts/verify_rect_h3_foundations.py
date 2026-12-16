#!/usr/bin/env python3
"""Strict scoped H3 interface check; does not claim complete H3 or verify H2 anew."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "ResearchVerification.Friedland.RectH3"
MODULES = ("ExactTarget", "TangentBridge", "CertificateBridge", "PrimeTrace", "Smoke",
           "PlateauProjection", "PaperAssembly")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def run(cmd, out):
    print("+", *cmd, flush=True)
    with out.open("w", encoding="utf-8") as log:
        p = subprocess.run(cmd, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
    s = out.read_text(encoding="utf-8", errors="replace")
    print(s, end="", flush=True)
    if p.returncode:
        raise RuntimeError(f"{cmd[0]} returned {p.returncode}; {out}")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--output", type=Path, required=True)
    ap.add_argument("--module", action="append", choices=MODULES,
                    help="focused module; omit for full seven-module check")
    args = ap.parse_args()
    out = ap.parse_args().output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    report = {"scope": "partial H3 proof modules only", "selected": args.module or list(MODULES), "commit": subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(), "modules": {}}
    report_file = out / "report.json"
    try:
        for name in (args.module or MODULES):
            module = PREFIX + "." + name
            source = ROOT / Path(*module.split(".")).with_suffix(".lean")
            raw = source.read_bytes()
            src = raw.decode()
            # All sources are intentionally small and contain no unchecked placeholders.
            if re.search(r"(?m)^\s*(?:axiom|constant)\s|\b(?:sorry|admit|native_decide)\b", src):
                raise RuntimeError(f"unchecked declaration in {module}")
            namespace = re.search(r"(?m)^namespace (\S+)$", src).group(1)
            declarations = re.findall(r"(?m)^#print axioms (\S+)$", src)
            if not declarations:
                raise RuntimeError(f"no audit declarations in {module}")
            rec = {"sha256": hashlib.sha256(raw).hexdigest(), "status": "started"}
            report["modules"][module] = rec
            run(["lake", "build", "--wfail", "+" + module], out / (name + ".build.log"))
            run(["lake", "env", "leanchecker", module], out / (name + ".kernel.log"))
            audit = out / (name + "Audit.lean")
            qnames = [namespace + "." + d for d in declarations]
            audit.write_text("import " + module + "\n" + "".join(
                "#print axioms " + q + "\n" for q in qnames), encoding="utf-8")
            auditlog = out / (name + ".axioms.log")
            run(["lake", "env", "lean", str(audit)], auditlog)
            log = auditlog.read_text(encoding="utf-8")
            result = {}
            for q in qnames:
                match = re.search("'" + re.escape(q) + r"' depends on axioms: \[([^\]]*)\]", log)
                if match:
                    actual = {a.strip() for a in match.group(1).split(",") if a.strip()}
                elif "'" + q + "' does not depend on any axioms" in log:
                    actual = set()
                else:
                    raise RuntimeError(f"missing axiom evidence: {q}")
                if not actual <= ALLOWED:
                    raise RuntimeError(f"unexpected axiom: {q}: {actual}")
                result[q] = sorted(actual)
            rec.update(status="kernel_checked", axioms=result)
            report_file.write_text(json.dumps(report, indent=2) + "\n")
        report["status"] = "PARTIAL_FOUNDATIONS_KERNEL_CHECKED"
        return 0
    except Exception as e:
        report["status"] = "FAILED_OR_INCOMPLETE"
        report["error"] = str(e)
        print(str(e), file=sys.stderr)
        return 1
    finally:
        report_file.write_text(json.dumps(report, indent=2) + "\n")
if __name__ == "__main__":
    raise SystemExit(main())
