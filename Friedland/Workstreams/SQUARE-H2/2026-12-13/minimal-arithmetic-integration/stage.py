#!/usr/bin/env python3
"""Assemble the already verified Boolean arithmetic proof with smaller imports.
The proof bodies and the 495 certificates are unchanged. All outputs are staged
inside the ephemeral CI checkout; nothing replaces the active old PC proof.
"""
import json,subprocess
from pathlib import Path
root=Path("Friedland/Workstreams/SQUARE-H2/2026-12-13")
dest=Path("ResearchVerification/Friedland/SquareH2")
sources=[{"path":"ResearchVerification/Friedland/PairIncidenceArithmetic.lean","blob":"3d81317c3a523b908cdc76ba7c70cdcd950e4486"},{"path":"Friedland/Workstreams/SQUARE-H2/2026-12-13/submission-kernel/ClosedSchurCore.lean","blob":"8b98514b65eae97cc26a1acb9a559e8a100ec88b"},{"path":"Friedland/Workstreams/SQUARE-H2/2026-12-13/compact-carry-generation/CompactCarry.lean","blob":"7eb2ed9a62a4de6fe10a63ed82270198a869190e"},{"path":"Friedland/Workstreams/SQUARE-H2/2026-12-13/submission-kernel/CompactCarryFast.lean","blob":"54ab4c96a941aafb76e8b7405c2ed77e1134aafe"},{"path":"Friedland/Workstreams/SQUARE-H2/2026-12-13/next-submission-integration/ExactCostBridge.lean","blob":"015fa9360ab2f4211e31802150dfe75ed4f463f6"},{"path":"Friedland/Workstreams/SQUARE-H2/2026-12-13/next-submission-integration/CompactScheduleBridge.lean","blob":"54465993a4ce03a4c4fec3ff8d7d5e2d1f2fad83"}]
def fetch(p):
    path=Path(p["path"])
    blob=subprocess.check_output(["git","hash-object",str(path)],text=True).strip()
    if blob!=p["blob"]:
        raise ValueError(f"source changed: {path}: {blob} != {p['blob']}")
    return path.read_text()
def body(s):
    return "\n".join(l for l in s.splitlines() if not l.startswith("import "))+"\n"
def write(name,s):
    p=dest/f"SimplifiedSubmission{name}.lean"
    if p.exists():raise ValueError(f"scratch target already exists: {p}")
    p.write_text(s)
    print(p,p.stat().st_size)
text=[fetch(p) for p in sources]
imports="""import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
"""
# The incidence arithmetic is also imported by the original geometry.
# Keep it at its original module identity, replacing ONLY its import header
# in this isolated checkout. Concatenating it into the bundle would introduce
# duplicate declarations when the original geometric dependency is loaded.
Path(sources[0]["path"]).write_text(imports+"\n"+body(text[0]))
write("ArithmeticBundle","import ResearchVerification.Friedland.PairIncidenceArithmetic\n"+"\n".join(body(s) for s in text[1:4]))
exact=text[4].replace("import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionClosedSchurCore","import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionArithmeticBundle")
write("ExactCostBridge",exact)
bridge=text[5].replace("import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCompactCarryAudit","import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionArithmeticBundle").replace("CompactCarryAudit.","CompactCarryFast.")
write("CompactScheduleBridge",bridge)
