#!/usr/bin/env python3
"""Prepare one timeout-only recovery workflow; preserve source/driver/check flags.

No GitHub write operation is performed. Only use a catalogued, locally audited
incomplete delta. Refuse fresh failures, accepted roots, and unknown templates.
"""
import argparse
import json
import re
from pathlib import Path
from audit_final_replay_inputs import filehash, need

# Exact templates for the three running jobs (last 20:20 JST continuations).
TEMPLATES = {
    "23_23": ("e69ce1d36d3f5c309286dca625936f016aa5337283f15cb48176f64ff5ec1b3a", 52),
    "23_24": ("7547a32b71ade29f30a6e44dc44538a5ba60f50b8d1ba5eefc9207bf91835082", 62),
    "23_26": ("83b382b441f7d15257947193f86de3f9a6a5d3996e02de7d8e670380caf19a59", 72),
}

def once(s, old, new):
    need(s.count(old) == 1, "template anchor missing/ambiguous: "+old)
    return s.replace(old, new)

def prepare(template, case, artifact, report, template_sha, expected):
    need(filehash(template) == template_sha, "base workflow SHA256 mismatch")
    need(artifact["case"] == report["case"] == case and
         artifact["id"] == report["artifact"], "receipt/case identity mismatch")
    need(report["accepted"] is False and report["checked"] > 0 and
         not report["failed_modules"] and not report["blocked_modules"],
         "not a clean partial delta: inspect before retry")
    aid = artifact["id"]; digest = artifact["sha256"]
    need(type(aid) is int and aid > 0 and re.fullmatch(r"[0-9a-f]{64}", digest),
         "invalid artifact ID/digest")
    s = template.read_text()
    need("partial_exact_latest" not in s, "already updated")
    # Download by ID and pin actual ZIP bytes before extracting.
    step = """      - name: Fetch and verify the newly audited partial ZIP
        env:
          GH_TOKEN: ${{ github.token }}
        shell: bash
        run: |
          set -euo pipefail
          test "$GITHUB_REPOSITORY" = "miracleyacchi-lab/open-math-research"
          p="$RUNNER_TEMP/partial_exact_latest.zip"
          curl --fail --silent --show-error --location --retry 2 --max-time 300 \\
            --max-filesize 536870912 -H "Authorization: Bearer $GH_TOKEN" \\
            -H 'Accept: application/vnd.github+json' --output "$p" \\
            "https://api.github.com/repos/$GITHUB_REPOSITORY/actions/artifacts/ARTIFACT_ID/zip"
          echo "ARTIFACT_DIGEST  $p" | sha256sum -c -
          mkdir "$RUNNER_TEMP/partial_exact_latest"
          unzip -q "$p" -d "$RUNNER_TEMP/partial_exact_latest"
          test -f "$RUNNER_TEMP/partial_exact_latest/receipt.json"
          test -f "$RUNNER_TEMP/partial_exact_latest/full_receipt.json"
""".replace("ARTIFACT_ID", str(aid)).replace("ARTIFACT_DIGEST", digest)
    # The first named step is the original verification command.
    i = s.index("      - name: ")
    s = s[:i] + step + s[i:]
    marker = '          test "${#args[@]}" -eq '
    need(s.count(marker) == 1, "unexpected multiple arg count checks")
    # Keep all earlier reuse inputs exactly as before.
    s = once(s, marker, '          test -f "$RUNNER_TEMP/partial_exact_latest/receipt.json"\n'
             '          args+=(--reuse-closure "$RUNNER_TEMP/partial_exact_latest")\n'+marker)
    if case == "23_26":
        s = once(s, marker+str(expected), marker+str(expected+2))
    else:
        s = once(s, "          expected="+str(expected)+"\n",
                 "          expected="+str(expected+2)+"\n")
    return s

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--case", choices=TEMPLATES, required=True)
    for name in ("template", "inventory", "registration", "output"):
        p.add_argument("--"+name, type=Path, required=True)
    p.add_argument("--inventory-sha", required=True)
    p.add_argument("--registration-sha", required=True)
    p.add_argument("--artifact-id", type=int, required=True)
    a = p.parse_args()
    need(filehash(a.inventory) == a.inventory_sha, "inventory digest mismatch")
    need(filehash(a.registration) == a.registration_sha, "registration digest mismatch")
    inv = json.loads(a.inventory.read_text())
    reports = json.loads(a.registration.read_text())
    c = next(c for c in inv["cases"] if c["case"] == a.case)
    need(c["latest_status"] != "accepted_case" and
         c["candidate_artifacts"][-1] == a.artifact_id, "not latest unresolved case artifact")
    artifact = next(v for v in inv["artifacts"] if v["id"] == a.artifact_id)
    report = next(v for v in reports if v["artifact"] == a.artifact_id)
    workflow = prepare(a.template,a.case,artifact,report,*TEMPLATES[a.case])
    with a.output.open("x") as f:
        f.write(workflow)

if __name__ == "__main__":
    main()
