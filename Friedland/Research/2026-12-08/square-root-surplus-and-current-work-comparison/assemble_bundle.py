"""Assemble the current reviewed bundle without changing component proofs."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT=Path(__file__).resolve().parent
REPO="miracleyacchi-lab/open-math-research"
OLD_COMMIT="ae5d0a1fae5f117bfb7392f23a9dea6a5b181cd9"
OLD_PATH="Friedland/Research/2026-12-08/unrestricted-core-deformation-linear-tail/"
NEW_PATH="Research/2026-12-08/square-root-surplus-and-current-work-comparison/"

def digest(data): return hashlib.sha256(data).hexdigest()
def blob(data): return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def read(name): return json.loads((ROOT/name).read_text())
def write(name,value):
    (ROOT/name).write_text(json.dumps(value,ensure_ascii=False,indent=2)+"\n")
def source(local,repository,ref,path,role,expected=None):
    data=(ROOT/local).read_bytes()
    if expected: assert blob(data)==expected,(local,"source blob mismatch")
    return dict(local=local,repository=repository,source_commit=ref,
                repository_path=path,git_blob=blob(data),sha256=digest(data),
                bytes=len(data),role=role)
def main():
    old=read("baseline/MANIFEST.json")
    sources=[]
    for row in old["files"]:
        local="baseline/"+row["path"]
        sources.append(source(local,REPO,OLD_COMMIT,OLD_PATH+row["path"],
                              "Unchanged previous complete research snapshot",row["git_blob"]))
    sources.append(source("baseline/MANIFEST.json",REPO,OLD_COMMIT,OLD_PATH+"MANIFEST.json",
                          "Manifest of the unchanged previous complete snapshot"))
    for row in read("mixed/SOURCE_PROVENANCE.json"):
        sources.append(source("mixed/"+row["local"],row["repository"],row["ref"],
                              row["path"],"Frozen actual-map or local-rank dependency",row["git_blob"]))
    for row in read("external/SOURCE_MANIFEST.json")["files"]:
        left,right=row["url"].split("/blob/",1)
        repository=left.removeprefix("https://github.com/")
        ref,path=right.split("/",1)
        sources.append(source("external/"+row["file"],repository,ref,path,
                              "Accepted external Lean source; relevant proof read, no local Lean replay",
                              row["blob_sha"]))
    for name,git in [("LICENSE","d645695673349e3947e8e5ae42332d0ac3164cd7"),
                     ("NOTICE","beec8fdffac2c6d8cf70589cb7cd1011a4a9fe2a")]:
        sources.append(source("external/"+name+".open-math-agents.txt",
                              "lefttosolve2/open-math-agents",
                              "16711f9120345d21a65dd6a58f48351f8805c90c",name,
                              "Unchanged Apache-2.0 license and attribution notice for included Lean sources",git))
    sources.sort(key=lambda r:r["local"])
    assert len({r["local"] for r in sources})==len(sources)
    write("SOURCE_MANIFEST.json",sources)
    index="# Exact source index\n\n"
    index+=f"{len(sources)} exact retained files. The baseline is the full previously saved snapshot; retaining it is not a new archive-wide reproof.\n\n"
    index+="Historical next_round/ paths in unchanged prose resolve inside baseline/. For earlier paths use the baseline's own SOURCE_MANIFEST.json and SOURCE_INDEX.md.\n\n"
    index+="| Local file | Pinned original | Git blob | Role |\n|---|---|---|---|\n"
    for row in sources:
        url=f'https://github.com/{row["repository"]}/blob/{row["source_commit"]}/{row["repository_path"]}'
        index+=f'| [{row["local"]}]({row["local"]}) | [source]({url}) | {row["git_blob"]} | {row["role"]} |\n'
    (ROOT/"SOURCE_INDEX.md").write_text(index)

    components=["geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md",
                "root/SQRT_TAIL_AND_BORDER_BANDS.md",
                "mixed/UNIVERSAL_PAIR_TRANSFER.md",
                "geometry/NU3_TRANSFER_LIMITS.md",
                "baseline/PROOF.md"]
    proof="# Integrated proof: square-root surplus and actual universal-pair transfer\n\n"
    proof+="2026-12-08 JST. The first four components are new in this continuation. The last component is the previous complete integrated proof, preserved verbatim as the mathematical baseline. Every component below is byte-for-byte identical to its separate file. No general solution or new Lean verification is claimed.\n\n"
    proof+="External progress and accepted-source comparison are in [external/EXTERNAL_PROGRESS_COMPARISON.md](external/EXTERNAL_PROGRESS_COMPARISON.md). Exact source provenance and reviews are in SOURCE_MANIFEST.json and REVIEW_LOCKS.json.\n\n"
    records=[]
    for name in components:
        data=(ROOT/name).read_bytes()
        assert data.endswith(b"\n"),name
        records.append(dict(path=name,sha256=digest(data),bytes=len(data)))
        proof+=f"<!-- BEGIN COMPONENT: {name} -->\n"+data.decode()+f"<!-- END COMPONENT: {name} -->\n\n"
    (ROOT/"PROOF.md").write_text(proof)
    write("PROOF_COMPONENTS.json",records)

    targets=[("geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md",["external/SQRT_GEOMETRY_REVIEW.md","ROOT_VERIFICATION.md"]),
             ("root/SQRT_TAIL_AND_BORDER_BANDS.md",["external/SQRT_TAIL_REVIEW.md","ROOT_VERIFICATION.md"]),
             ("mixed/UNIVERSAL_PAIR_TRANSFER.md",["geometry/MIXED_TRANSFER_REVIEW.md","ROOT_VERIFICATION.md"]),
             ("geometry/NU3_TRANSFER_LIMITS.md",["ROOT_VERIFICATION.md"])]
    locks=[]
    for target,reviews in targets:
        h=digest((ROOT/target).read_bytes())
        for review in reviews: assert h in (ROOT/review).read_text(),(target,review)
        locks.append(dict(target=target,sha256=h,reviews=reviews))
    write("REVIEW_LOCKS.json",locks)

    ph=digest((ROOT/"PROOF.md").read_bytes())
    ledger=f"""
<!-- square-root-surplus-current-work-comparison-20261208 -->
## 2026-12-08 — Square-root surplus extension, exact critical bands, and verified current-work comparison

M (written universal proofs and independent hash-pinned reviews), C (executed exact controls), O (assigned square parent remains OPEN; new geometry not Lean verified). Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2. Start main 8b13fd02e79867e8c44680e93c3b9d3cc4a2f6cc, ledger2c17b2786fed67b78c88a5b8258814d5b31e27db; workflow and VERIFICATION read. The prior complete package ae5d0a1fae5f117bfb7392f23a9dea6a5b181cd9 remained frozen and is included verbatim as baseline/. A later read at main9bcd36a57354e8c79f95c84d9ae0f2fb3d669904 found the same Friedland ledger. Publication uses a fresh non-force expected-head update and preserves concurrent work.

- [Overview]({NEW_PATH}README.md), [verbatim integrated proof]({NEW_PATH}PROOF.md), [source index]({NEW_PATH}SOURCE_MANIFEST.json), [verification]({NEW_PATH}ROOT_VERIFICATION.md). Integrated proof SHA256 {ph}. The full previous139-file bundle, nine additional exact source/license/notice copies, four new proof components, and independent reviews are retained.
- **Current external comparison completed, not used as an unchecked shortcut.** The current official repository is lefttosolve2/open-math-agents. Checked the main problem, exact assigned parent, nearby reductions and a30-PR update sample. PR186099 and PR219231 are merged accepted square reduction/four-slice witnesses; PR220977 is the accepted odd-paired lift (JST Dec8 03:57, with its prior mattdorman construction credited). The accepted simultaneous_surjectivity polynomial lemma supplies the same-actual-parameter finite-open compatibility used in the new argument. The odd-paired lift retains its exact critical equality and ordinary marked-specimen input; no unproved identification with arbitrary mixed arms is assumed. PR187667,187396,190253,200324 remain open proof candidates; skipped public checks are not acceptance. PR169348 independently re-read open,merged=false, and is not a dependency. Exact statuses, timestamps and three blob-matched Lean sources are saved. No external write, comment, lease or submission.
- **New full universal nu1 detector range.** For a=2s+1>=49,rho=s-1, let T=max{{t>=0:t(t-1)<rho,3t+13<rho}}=min(floor((1+sqrt(4rho-3))/2),floor((rho-14)/3)). Every positive gamma<=rho+T with a+gamma=0mod4 has an actual full-gamma universal detector at the star core, and by the previous unrestricted-deformation theorem on a nonempty unrestricted core open. G=rho+T-((a+rho+T)mod4). Source SHA349774b13813980149ed276519bf1f03bdb2f5e625d968ba4baea775b562efd8. New Ferrers orientation: n=rho+u and u(u-1)<rho force n>u^2, so one width is>=u+1; reverse offsets fit every actual reserved slot. Actual overflow coefficients, uniqueL3 shift, coefficient-gap support, growing first-level covector opens and strict incidence bounds are proved for all lower admissible gamma as well as the top.
- **Exact critical consequence.** Z(g)=as^2-(a+g)(a+2s-2)/4, M(g)=s+2ceil(Z(g)/g). Every m>=M(G),m=smod2 spans at exactly R_a(m)=ceil(am^2/(a+2m-2)). M(G)=a^2-sqrt(2)a^(3/2)+O(a), improving the old same-parity a^2+O(a) threshold. At every carry gammaD=C+4sigma with C=a(a-2)^2 and0<=sigma<D determines the current admissible gamma<=G; gamma q-Z=sigma closes that exact count. Source SHA52f0cee8e81bf45f893e372c8bc79182d56267eee055ec21c27fefb0e448aca2.
- **Additional opposite-parity bands, without overclaiming a new both-parity tail.** For m>=M(G) of the other parity, the exact condition R_a(m)-R_a(m-1)=s+1 permits the inherited width-one border, with excess2q+2k-s^2>0. Equivalently all integer widths M(g)<=m<C/(2(g-2))-(a-2)/2 are covered for admissible2<g<=G. Example a57: even m>=2754 (old3166), plus every2754<=m<=2945. Example a1001: even m>=961928 (old1000502), plus every961928<=m<=965650. The previous both-parity m>=ceil(a^2+9a/2+64) result remains valid; the smaller-increment opposite-parity remainder above the old nu3 cap remains open. Final original tangent minor degree<=2am^2 gives fixed Fin(2am^2+1) factors before forallT.
- **New universal pair coefficient criterion and actual deformation matrix.** Every subspace S<=W with dimS<=d is detected by some P0+lambdaP1 iff T_d:W^d->Q^(d+1) is injective, without dimW=d. The coefficient span and restricted Cramer-minor degree bound prove both directions, including numerical zeros of a chosen polynomial kernel vector. The fixed raw J_d retains all original local constraints and repeated actual receiver columns; its injection is equivalent to receiver injection plus the universal pair condition in the changing actual quotient. It is open even if the pair kernel dimension drops; other groups retain explicit constant-rank charts. Necessary size filter d dimW<=(d+1)dimQ gives special excess e<=s+1+floor(s/d), at most1 in the tight case. No general actual J_d witness or new small-format rank is asserted. Final source SHA0b11b093fa390e4e8095707b61fa7a4cf6020a4695a8b5dadaa7ac8cd91cc5bb.
- **Construction limitations and a corrected scope.** The old zero-E-tail nu3 lift has N=a-5,d=gamma-1 and each E matrix rank<=2(N-d), leaving total homogeneous nullity>=4(gamma-rho) if gamma>rho. Naive E-only padding adds formal residual rows that vanish on the embedded old conormal. These rule out those transfers only. At a coordinate mixed mark, universal joint detection forces no invisible active cells, no shared active receiver cell, and coefficient-space dimension<=1 for active d_G>=2. The initial corollary was corrected after independent review: it injects the entire special ACTIVE sum only. Generic-zero inactive kernels may jump. Added an actual m4 negative control with generic dimensions(2,0),special(6,6),active rank6 and full source12,target6.
- **Executed verification.** Geometry:199978 cap/inequality cases,15869 new-range surplus cases,224708 Ferrers assignments (and199964 linear-stripe numerical-range checks). Arithmetic:238 dimensions,23062 surplus levels,137658 critical/carry samples,114834 border samples,183560 contiguous-band samples. Mixed:32 exact controls at primes101/1009, including2 inactive-jump negatives. Root reran all final scripts; independent reviews pin exact source hashes. Baseline and new manifests/proof-component bytes are checked; finite tests do not prove the infinite claims by extrapolation.
- **Remaining tasks.** General odd small widths, the unresolved opposite-parity remainder band, a full reserved-only detector beyond the sqrt range, and an actual common-factor J_d witness remain. Star-containing invariant planes alone extend to gamma<=3a/5 for a>=77; that is not a universal theorem for all invariant planes. No global literature-priority claim, archive-wide independent reproof, new geometric Lean verification, official submission, or automation modification.
"""
    (ROOT/"LEDGER_ENTRY.md").write_text(ledger.lstrip("\n"))
    manifest=[]
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or "__pycache__" in p.parts or p==ROOT/"MANIFEST.json": continue
        data=p.read_bytes()
        manifest.append(dict(path=p.relative_to(ROOT).as_posix(),bytes=len(data),
                             sha256=digest(data),git_blob=blob(data)))
    write("MANIFEST.json",dict(date="2026-12-08 JST",files=manifest))
    archive=ROOT.parent/"friedland_sqrt_surplus_20261208.zip"
    with zipfile.ZipFile(archive,"w",zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for row in manifest+[dict(path="MANIFEST.json")]:
            name=row["path"]
            info=zipfile.ZipInfo("friedland_sqrt_surplus_20261208/"+name,date_time=(2026,12,8,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o644<<16
            z.writestr(info,(ROOT/name).read_bytes())
    print(json.dumps(dict(status="ASSEMBLED",files=len(manifest)+1,sources=len(sources),
        proof_sha256=ph,archive=str(archive),archive_sha256=digest(archive.read_bytes()),
        archive_bytes=archive.stat().st_size)))
if __name__=="__main__": main()

