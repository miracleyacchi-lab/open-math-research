#!/usr/bin/env python3
"""Pinned-source H2 submission inventory; never a proof or official verdict."""
from __future__ import annotations
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

ROOT = "ResearchVerification"
PREFIX = ROOT + "."
SQUARE = PREFIX + "Friedland.SquareH2."
RECT = PREFIX + "Friedland.RectH2."
LIMIT = 512 * 1024  # historical advisory; not a confirmed current checker cap
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(.+)$")
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9.]*\Z")
FLAGS = {
    "diagnostic_command": re.compile(r"(?m)^\s*#(?:print|check|eval|reduce|guard|exit)\b"),
    "custom_elaboration": re.compile(r"(?m)^\s*(?:(?:private|local|scoped)\s+)*(?:macro(?:_rules)?|syntax|elab(?:_rules)?|initialize|run_cmd|simproc|notation)\b"),
    "possible_forbidden_tokens": re.compile(r"\b(?:sorry|admit|native_decide|unsafe|implemented_by|sorryAx|reduceBool|reduceNat)\b"),
    "double_quote": re.compile(r'"'),
}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def imports(src):
    """Parse the project's ordinary Lean header, including nested comments."""
    depth = 0
    out = []
    for raw in src.splitlines():
        i = 0
        code = []
        while i < len(raw):
            pair = raw[i:i+2]
            if pair == "/-":
                depth += 1
                i += 2
            elif depth and pair == "-/":
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif pair == "--":
                break
            else:
                code.append(raw[i])
                i += 1
        line = "".join(code).strip()
        if not line or line in {"module", "prelude"}:
            continue
        m = IMPORT.fullmatch(line)
        if not m:
            if re.match(r"^(?:(?:public|private|meta)\s+)*import\b", line):
                raise ValueError("unsupported import header: " + line[:160])
            return out
        names = m.group(1).split()
        if not names or not all(NAME.fullmatch(x) for x in names):
            raise ValueError("unsupported import names: " + line[:160])
        out.extend(names)
    if depth:
        raise ValueError("unclosed header comment")
    return out


class Inventory:
    def __init__(self, repo, ref):
        self.repo = repo
        self.sha = git(repo, "rev-parse", "--verify", ref+"^{commit}").decode().strip()
        self.files = {}
        for record in git(repo, "ls-tree", "-r", "-l", "-z", self.sha,
                          ROOT, ROOT+".lean").split(b"\0"):
            if not record:
                continue
            header, path = record.split(b"\t", 1)
            _, typ, oid, size = header.decode().split()
            path = path.decode()
            if typ == "blob" and path.endswith(".lean"):
                self.files[path[:-5].replace("/", ".")] = (oid, int(size))
        self.proc = subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.entries = {}

    def close(self):
        self.proc.stdin.close()
        self.proc.stdout.close()
        if self.proc.wait():
            raise RuntimeError("cat-file failed")

    def entry(self, mod):
        if mod not in self.entries:
            if mod not in self.files:
                raise ValueError("missing research module: "+mod)
            oid, size = self.files[mod]
            self.proc.stdin.write((oid+"\n").encode())
            self.proc.stdin.flush()
            h = self.proc.stdout.readline().decode().split()
            if h != [oid, "blob", str(size)]:
                raise ValueError("unexpected blob header for "+mod)
            data = self.proc.stdout.read(size)
            if len(data) != size or self.proc.stdout.read(1) != b"\n":
                raise ValueError("truncated blob for "+mod)
            src = data.decode("utf-8")
            self.entries[mod] = {
                "module": mod, "blob": oid, "bytes": size,
                "imports": imports(src),
                # Raw-source review hints can include comments, strings, etc.
                # These are NOT official linter errors or a safety verdict.
                "review_flags": [name for name, pattern in FLAGS.items()
                                 if pattern.search(src)],
            }
        return self.entries[mod]

    def closure(self, roots):
        order, seen, visiting, external = [], set(), set(), set()
        def walk(mod):
            if mod in visiting:
                raise ValueError("cyclic imports: "+mod)
            if mod in seen:
                return
            visiting.add(mod)
            for dep in self.entry(mod)["imports"]:
                if dep in self.files or dep == ROOT or dep.startswith(PREFIX):
                    walk(dep)
                else:
                    external.add(dep)
            visiting.remove(mod)
            seen.add(mod)
            order.append(mod)
        for root in roots:
            walk(root)
        return order, sorted(external)

    def report(self, roots):
        order, external = self.closure(roots)
        entries = [self.entry(m) for m in order]
        branches = {}
        for root in roots:
            for dep in self.entry(root)["imports"]:
                if dep in self.files:
                    branches[dep] = set(self.closure([dep])[0])
        count = Counter(m for branch in branches.values() for m in branch)
        return {
            "roots": roots,
            "reachable_modules": len(order),
            "raw_source_bytes": sum(e["bytes"] for e in entries),
            "largest_modules": sorted(
                ({"module": e["module"], "bytes": e["bytes"]} for e in entries),
                key=lambda e: -e["bytes"])[:20],
            "above_historical_byte_budget": sum(e["bytes"] > LIMIT for e in entries),
            "review_flag_counts": dict(Counter(f for e in entries for f in e["review_flags"])),
            "external_imports": external,
            "shared_direct_dependency_modules": sum(n > 1 for n in count.values()),
            "direct_branches": {
                dep: {"modules": len(mods),
                      "bytes": sum(self.files[m][1] for m in mods),
                      "unique_modules": sum(count[m] == 1 for m in mods)}
                for dep, mods in branches.items()
            },
            "dependency_first": entries,
        }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=Path("."))
    p.add_argument("--ref", default="HEAD")
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--target", action="append", help="override default roots")
    a = p.parse_args()
    inv = Inventory(a.repo, a.ref)
    try:
        targets = ({"selected": a.target} if a.target else {
            "square_exact_source": [SQUARE+"CompleteSquareH2"],
            "rect_conditional_assembly": [RECT+"PaperAssembly"],
            "rect_current_route": sorted(m for m in inv.files if m.startswith(RECT)),
        })
        report = {
            "commit": inv.sha,
            "all_research_lean_modules": len(inv.files),
            "square_route_source_count": sum(m.startswith(SQUARE) for m in inv.files),
            "rect_route_source_count": sum(m.startswith(RECT) for m in inv.files),
            "official_protocol": "https://lefttosolve.com/join",
            "protocol_checked": "2026-12-13",
            "max_files_per_batch": 200,
            "max_reduction_children": 4,
            "checker_minutes_per_file": 30,
            "checker_memory_approx_gb": 7,
            "historical_advisory_file_bytes": LIMIT,
            "official_eligibility": "not established; no Lean or official checker run",
            "targets": {key: inv.report(roots) for key, roots in targets.items()},
            # These existing mathematical endpoints overlap. Their source
            # closures are NOT a partition and do not count official files.
            "square_candidate_boundaries": {
                m: {
                    "reachable_modules": len(inv.closure([SQUARE+m])[0]),
                    "source_bytes": sum(inv.files[d][1] for d in inv.closure([SQUARE+m])[0]),
                }
                for m in (
                    "SubmissionCuts", "EvenAnalyticClosure", "EvenAnchorIntegration",
                    "SmallOddAnchorDispatch", "OddFiniteIntegration",
                    "TorusAnchor13_258",
                )
                if SQUARE+m in inv.files
            },
        }
        a.output.write_text(json.dumps(report, ensure_ascii=False, indent=2)+"\n")
        for key, item in report["targets"].items():
            print(key, json.dumps({k: item[k] for k in (
                "reachable_modules", "raw_source_bytes", "above_historical_byte_budget",
                "review_flag_counts", "shared_direct_dependency_modules")}))
        print("SQUARE_CANDIDATE_BOUNDARIES", json.dumps(report["square_candidate_boundaries"]))
        for key, item in report["targets"].items():
            print(key, "REVIEW_CANDIDATES", json.dumps([
                {"module": e["module"], "blob": e["blob"], "flags": e["review_flags"]}
                for e in item["dependency_first"]
                if {"custom_elaboration", "possible_forbidden_tokens"} & set(e["review_flags"])
            ]))
        print("INVENTORY_ONLY", inv.sha)
    finally:
        inv.close()


if __name__ == "__main__":
    main()
