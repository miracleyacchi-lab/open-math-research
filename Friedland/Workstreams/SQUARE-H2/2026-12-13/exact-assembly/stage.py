#!/usr/bin/env python3
"""Stage the complete conditional endpoint in an isolated checkout.
The active repository proof is not rewritten. No full-root build.
"""
from pathlib import Path
import subprocess,sys
root=Path("Friedland/Workstreams/SQUARE-H2/2026-12-13")
dest=Path("ResearchVerification/Friedland/SquareH2")
subprocess.run([sys.executable,str(root/"minimal-arithmetic-integration"/"stage.py")],check=True)
def stage(src,name):
    p=dest/("SimplifiedSubmission"+name+".lean")
    if p.exists():raise ValueError(f"already exists: {p}")
    p.write_text((root/src).read_text())
    print(p,p.stat().st_size)
for src,name in [
 ("submission-kernel/HeadGap.lean","HeadGap"),
 ("restricted-head/ValidHeadGap.lean","ValidHeadGap"),
 ("restricted-head/RestrictedHead.lean","RestrictedHead"),
 ("restricted-head/RestrictedLayout.lean","RestrictedLayout"),
 ("refined-uniform-bands/UniformBands.lean","UniformBands"),
 ("exact-assembly/RestrictedAllocationBridge.lean","RefinedAllocationBridge"),
 ("complete-coverage/CompleteCoverage.lean","CompleteCoverage"),
 ("complete-coverage/MiddleCodes.lean","MiddleCodes"),
 ("restricted-cross-certificates/RestrictedCrossCertificates.lean","RestrictedCrossCertificates"),
 ("restricted-provider-bridge/RestrictedProviderBridge.lean","RestrictedProviderBridge"),
 ("exact-assembly/ExactAssembly.lean","ExactAssembly"),
 ("exact-assembly/SubmissionEndpoint.lean","SubmissionEndpoint"),
 ("sparse-jet-replay/SparseReplay1009.lean","SparseReplay1009"),
 ("sparse-jet-replay/SparseJetUnits.lean","SparseJetUnits"),
 ("exact-assembly/AllJetUnits.lean","AllJetUnits")]:
    stage(src,name)
# Do not import the old dense pilots as dependencies of the new endpoint.
src=(root/"restricted-direct-jet"/"RestrictedDirectJet.lean").read_text()
marker="/- Pilot proofs only."
if marker not in src:raise ValueError("missing exact pilot split marker")
src=src.split(marker,1)[0]+"\nend ResearchVerification.Friedland.SquareH2.RestrictedDirectJet\n"
p=dest/"SimplifiedSubmissionRestrictedDirectJet.lean"
if p.exists():raise ValueError("direct jet stage already exists")
p.write_text(src)
# Same original namespace/module identity; replace only in this checkout.
for src in (root/"restricted-assembly").glob("*.lean"):
    (dest/src.name).write_text(src.read_text())
    print("staged restricted geometry",src.name)
