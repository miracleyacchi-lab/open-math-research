#!/usr/bin/env python3
"""Record module-only Lean evidence without claiming a full-project build."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
MODULE = "ResearchVerification.Friedland.SparseRootNorm"
SOURCE = ROOT / "ResearchVerification/Friedland/SparseRootNorm.lean"
EXPECTED = {
    "norm_ne_zero", "eval_norm_eq_zero", "norm_natDegree_le",
    "sparse_shared_roots_card_le", "sparse_shared_roots_card_le_twice",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "1")

commands = [
    ["python3", "scripts/lean_preflight.py", "--json"],
    ["lean", "--version"],
    ["lake", "build", "--wfail", MODULE],
    ["lake", "env", "lean", "-DwarningAsError=true", str(SOURCE.relative_to(ROOT))],
    ["lake", "env", "leanchecker", MODULE],
]
results = []
for command in commands:
    result = subprocess.run(command, cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    results.append({"command": command, "exit_code": result.returncode,
                    "stdout": result.stdout, "stderr": result.stderr})
    if result.returncode:
        raise SystemExit(json.dumps(results[-1], indent=2))

dependencies = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",
                              results[3]["stdout"]):
    if name.startswith(MODULE + "."):
        short = name[len(MODULE) + 1:]
        used = {part.strip() for part in axioms.split(",") if part.strip()}
        assert used <= ALLOWED, (short, used)
        dependencies[short] = sorted(used)
assert set(dependencies) == EXPECTED, dependencies
preflight = json.loads(results[0]["stdout"])
report = {
    "status": "PASS",
    "scope": "Strict build, source compilation, printed theorem axioms and kernel replay for one active module; full-project status comes from CI.",
    "module": MODULE,
    "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "verification_input_sha256": preflight["verification_input_sha256"],
    "static_active_module_count": preflight["active_module_count"],
    "theorem_axioms": dependencies,
    "commands": results,
}
(HERE / "LEAN_LOCAL_CHECKS.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({key: value for key, value in report.items() if key != "commands"}, indent=2))
