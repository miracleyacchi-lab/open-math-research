#!/usr/bin/env python3
"""Read sealed artifacts without replay. Staged or failed proofs never count."""
import csv, hashlib, json, re, sys
from pathlib import Path

root = Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parent).resolve()
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def phase(path):
    s = path.read_text(encoding="utf-8")
    for line in reversed(s.splitlines()):
        if line.startswith("{"):
            d=json.loads(line)
            if {"exit","wallSeconds","peakChildKiB"} <= d.keys():
                return d["exit"],d["wallSeconds"],d["peakChildKiB"]
        m=re.fullmatch(r"wall=([\d.]+) peakKiB=(\d+) exit=(\d+)",line)
        if m: return int(m[3]),float(m[1]),int(m[2])
    raise ValueError(f"missing metrics: {path}")

def check(r,mod=None):
    if mod is None: mod=r.stem
    base=r.parent.parent if r.parent.name=="log" else r.parent
    if re.fullmatch(r"[0-9a-f]{64} strict22-independent\n?",r.read_text()):
        manifest=r.with_suffix(".SHA256")
        if not manifest.is_file():
            source_hash=r.read_text().split()[0]
            matches=[x for x in r.parent.glob(mod+".*.SHA256")
                if x.read_text().startswith(source_hash+"  ")]
            if len(matches)!=1:
                raise ValueError(f"ambiguous timestamped seal: {r.relative_to(root)} {matches}")
            manifest=matches[0]
    else:
        manifest=r
    entries={}
    for line in manifest.read_text().splitlines():
        h,s=line.split(maxsplit=1)
        recorded=Path(s.lstrip("*"))
        # Some upstream receipts record absolute replay paths. Their last
        # two components are always Source/, obj/ or log/ inside this stage.
        if recorded.is_absolute():
            if recorded.parent.name not in {"Source","obj","log"}:
                raise ValueError(f"unsupported absolute receipt entry: {r.relative_to(root)}")
            recorded=Path(*recorded.parts[-2:])
        f=(base/recorded).resolve()
        if not f.is_relative_to(base) or not f.is_file() or sha(f)!=h:
            raise ValueError(f"hash/path mismatch: {r.relative_to(root)} {s}")
        if r.parent.name=="Higher" and recorded.parts[0]!="Verified":
            continue
        entries[f.name]=(f,h)
    strict=[k for k in entries if k in {mod+".strict",mod+".strict.log"} or (k.startswith(mod+".R") and k.endswith(".strict.log")) or re.fullmatch(re.escape(mod)+r"\.[0-9]+\.strict",k)]
    kernel=[k for k in entries if k in {mod+".kernel",mod+".kernel.log"} or (k.startswith(mod+".R") and k.endswith(".kernel.log")) or re.fullmatch(re.escape(mod)+r"\.[0-9]+\.kernel",k)]
    if mod+".strict" in strict: strict=[mod+".strict"]
    if mod+".kernel" in kernel: kernel=[mod+".kernel"]
    if len(strict)!=1 or len(kernel)!=1:
        raise ValueError(f"ambiguous phase logs: {r.relative_to(root)} {mod}")
    required=[mod+".lean",mod+".olean",strict[0],kernel[0]]
    if not all(k in entries for k in required):
        raise ValueError(f"receipt misses source, object, or a verification log: {r.relative_to(root)}")
    m=[phase(entries[k][0]) for k in required[-2:]]
    if any(e!=0 for e,_,_ in m) or m[0][1]>22 or m[1][1]>17:
        raise ValueError(f"exit or strict cap violation: {r.relative_to(root)}")
    # Independent verification is independently timed; its ceiling is set by the runner.
    proof_log=entries[required[-2]][0].read_text()
    human_log=required[-2].removesuffix(".strict")+".log"
    if human_log in entries: proof_log+=entries[human_log][0].read_text()
    if re.search(r"(?:sorryAx|Lean\.ofReduceBool|native_decide|ofReduceBool)",proof_log):
        raise ValueError(f"forbidden axiom or tactic in accepted log: {r.relative_to(root)}")
    axioms=set()
    for v in re.findall(r"depends on axioms: \[(.*?)\]",proof_log,re.S):
        axioms.update(x.strip() for x in v.split(",") if x.strip())
    if axioms-{"propext","Classical.choice","Quot.sound"}:
        raise ValueError(f"unexpected axiom: {r.relative_to(root)} {sorted(axioms)}")
    return [str(r.relative_to(root)),mod,entries[mod+".lean"][1],entries[mod+".olean"][1],m[0][1],m[1][1],m[0][2],m[1][2],
            ",".join(sorted(axioms)) or ("none" if "does not depend on any axioms" in proof_log else "no audited declaration in module")]

w=csv.writer(sys.stdout,delimiter="\t",lineterminator="\n")
w.writerow(["receipt","module","source_sha256","object_sha256","strict_sec","kernel_sec","strict_peak_kib","kernel_peak_kib","audited_axioms"])
for r in sorted(root.rglob("*.accepted")):
    parts=r.relative_to(root).parts
    admissible_log = r.parent.name=="log" and (
        len(parts)==3 or (len(parts)==4 and parts[0]=="G29" and re.fullmatch(r"Next[0-9]+",parts[1])) or (len(parts)==4 and parts[:2]==("Endpoints","D8Official")))
    if not admissible_log and r.parent!=root/"G9": continue
    w.writerow(check(r))
r=root/"Higher"/"Verified"/"SHA256SUMS"
if not r.is_file(): r=root/"Higher"/"SHA256SUMS"
if r.is_file():
    for line in r.read_text().splitlines():
        _,f=line.split(maxsplit=1)
        if f.endswith(".lean") and (r.parent.name!="Higher" or f.startswith("Verified/")):
            w.writerow(check(r,Path(f).stem))
for side in ("Endpoints","HighValid","General"):
    r=root/side/"Verified"/"SHA256SUMS"
    if r.is_file():
        for line in r.read_text().splitlines():
            _,f=line.split(maxsplit=1)
            if f.endswith(".lean"):
                w.writerow(check(r,Path(f).stem))
