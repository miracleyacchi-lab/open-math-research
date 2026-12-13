#!/usr/bin/env python3
"""Emit a local Lean proof body, with no assertion of OMA.solution.

Run at the repository root. The rect slice list refers to the exact Lean
declaration ranges for the specified source hashes. Regenerate the list if
the source changes. Square endpoint mode expects the staged simplified
sources in a disposable checkout. The head mode works on an ordinary checkout.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

BASE = Path("Friedland/Workstreams")
RDIR = BASE / "RECT-H2/2026-12-13/conditional-single-file"
SDIR = BASE / "SQUARE-H2/2026-12-13"
PREFIX = "ResearchVerification.Friedland.SquareH2.SimplifiedSubmission"
OVERLAYS = dict(CrossKernel="submission-kernel",
                FieldPolynomialTransfer="modular-polynomial-transfer",
                LiteralParameterGlue="literal-parameter-glue",
                LiteralAdaptedEquations="literal-adapted-equations",
                ProjectedHead="projected-head",
                ProjectedBorder="projected-border",
                ProjectedCases="projected-cases",
                CompleteCoverage="complete-coverage",
                ProjectedCoverage="projected-coverage")
CAP = 512 * 1024


def rectangular(repair=False):
    manifest = json.loads((RDIR / "slices.json").read_text())
    if repair:
        # Both appended modules are retained in full, without line slicing.
        extra = json.loads((RDIR.parent / "unequal-and-capacity/extension.json").read_text())
        if manifest.keys() & extra.keys() or any(ranges for _, ranges in extra.values()):
            raise ValueError("overlapping or sliced extensions")
        manifest.update(extra)
    lines = ["import Mathlib"]
    for path, (digest, ranges) in manifest.items():
        data = Path(path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("source has changed, retrace " + path)
        source = data.decode()
        drop = {n for a, b in ranges for n in range(a, b+1)}
        source = re.sub(r"(?s:/-.*?-/)|--[^\n]*",
                        lambda m: "\n" * m[0].count("\n"), source)
        if "/-" in source or "-/" in source:
            raise ValueError("unexpected nested comment in " + path)
        lines.append("section")
        notation = {}
        for n, t in enumerate(source.splitlines(), 1):
            if t.startswith(("import ", "#print ", "set_option autoImplicit")):
                continue
            a = re.fullmatch('local notation "([A-Za-z])" => (.*)', t)
            if a:
                notation[a[1]] = "(" + a[2] + ")"
                continue
            if t.startswith("end "):
                notation.clear()
            if n in drop:
                while lines[-1].startswith(("omit ", "set_option ")) and lines[-1].endswith(" in"):
                    lines.pop()
                continue
            if not t.strip():
                continue
            for k, replacement in notation.items():
                t = re.sub(r"(?<![\w.])"+k+r"(?![\w'])", lambda _: replacement, t)
            lines.append(t.rstrip())
        lines.append("end")
    return "\n".join(lines)+"\n"


def square(entry):
    if entry in ("ProjectedCases", "ProjectedCoverage"):
        # The small file isolates two declarations of the heavy assembly.
        # Require both to agree with their actual definitions.
        lean = (SDIR / "projected-cases/ProjectedCases.lean").read_text()
        for src, pattern in [("complete-coverage/CompleteCoverage.lean",
                              r"(?m)^def literal : [^\n]+"),
                             ("exact-assembly/ExactAssembly.lean",
                              r"(?ms)^def LiteralInputs : Prop :=.*?(?=\n\n)")]:
            expected = re.search(pattern, (SDIR / src).read_text())
            actual = re.search(pattern, lean)
            if expected is None or actual is None or expected[0].strip() != actual[0].strip():
                raise ValueError("stale case definition: " + src)
        if entry == "ProjectedCoverage":
            joined = (SDIR / "projected-coverage/ProjectedCoverage.lean").read_text()
            core = lean[lean.index("open SquareWidthAnchors LiteralParameterGlue"):
                        lean.index("theorem to_literal")].strip()
            if core != joined[joined.index("open SquareWidthAnchors LiteralParameterGlue"):
                              joined.index("theorem exact_of_projected")].strip():
                raise ValueError("projected certificate declarations diverged")
    head = entry != "SubmissionEndpoint"
    bodies = {}
    visiting = set()

    def visit(name):
        if name in bodies:
            return
        if name in visiting or not re.fullmatch(r"ResearchVerification(?:\.[A-Za-z0-9_]+)+", name):
            raise ValueError(name)
        visiting.add(name)
        path = Path(name.replace(".", "/")+".lean")
        if head and name.startswith(PREFIX):
            leaf = name[len(PREFIX):]
            path = SDIR / OVERLAYS[leaf] / (leaf+".lean")
        block = ["", "-- "+name, "section"]
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                for dep in line.split("--", 1)[0].split()[1:]:
                    if dep != "Mathlib" and not dep.startswith("Mathlib."):
                        visit(dep)
                block.append("")
            elif not line.startswith(("#print axioms", "set_option autoImplicit")):
                block.append(line)
        bodies[name] = "\n".join(block+["", "end"])+"\n"
        visiting.remove(name)

    visit(PREFIX + entry)
    body = "import Mathlib\n" + "".join(bodies.values())
    if not head:
        for old, new in [("«prefix»", "cumulativeCount"),
                         ("«partial»", "partialMapData"),
                         ("macro_cross", "assembled_cross")]:
            if new in body:
                raise ValueError("name collision: " + new)
            body = body.replace(old, new)
    return body


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    routes = {"square-head": "ProjectedHead", "square-border": "ProjectedBorder",
              "square-cases": "ProjectedCases", "square-coverage": "ProjectedCoverage",
              "square-endpoint": "SubmissionEndpoint"}
    parser.add_argument("mode", choices=["rect", "rect-repair", *routes])
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    body = (square(routes[args.mode]) if args.mode in routes
            else rectangular(repair=args.mode == "rect-repair"))
    if "theorem OMA.solution" in body:
        raise ValueError("unexpected official claim")
    if "proofs" in args.output.resolve().parts or args.output.suffix != ".lean":
        parser.error("write a new local .lean outside proofs/")
    with args.output.open("x", encoding="utf-8") as f:
        f.write(body)
    data = body.encode()
    print(json.dumps(dict(mode=args.mode, bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                          fits_default_size=len(data) <= CAP, submission=False)))


if __name__ == "__main__":
    main()
