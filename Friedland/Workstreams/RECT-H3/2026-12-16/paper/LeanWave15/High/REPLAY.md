# Wave 15: projective records for the 25–47 high flank

**M / Lean.** The last theorem is
`RectangularH3.Projective.shared_record`: for **one fixed output**, one genuine
matrix on all input coordinates and a single evaluation array yield full owner
row rank and a trivial simultaneous list kernel. It assumes explicit visits
(ea,et,ha,ht), permutations of anchor/tail coordinates (aa,tt), and displayed
integer size inequalities per input. It does not assume a rank or genericity
hypothesis. The theorem holds over any infinite field. The proof uses
compatible principal opens via the earlier checked ContactOpen module.

* ProjectiveWitness through ProjectiveParameters prove PROJECTIVE_RECORD §1:
  k anchors + u free vectors in dimension k+t, output d, d≥1, d≤k+t and
  (k+u)(d−1)+1≤(k+t)d. The new direct coordinate witness uses one common
  corner and d−1 correction slots per surplus vector. It covers u≤t too.
  The common affine open also forces the projection onto, all projected marks
  nonzero, and independent free owners when u≤k+t.
* ProjectiveDual through ProjectiveLocal prove §3. The actual local map Φ
  has zero kernel on the owner orthogonality domain. The simultaneous
  coordinate tests hold with **any** assignments of output vectors to
  omitted tail positions. The theorem projective_record_local takes the
  untruncated numerical gates p+u+d≤a and p+u+(k−q)₊(d−1)+1≤a,
  with p≤k,q, k+u≤a, q≤d, 1≤r≤d; r is the actual output dimension.
* ProjectiveTrace, ProjectiveVisits, ProjectiveAssembly and ProjectiveShared
  prove the trace relation and §4 input-column assembly at a single output.
  NoList keeps the actual owner equations. The missing anchor coordinate
  is recovered by trace, not counted as a separate degree of freedom.

**O / not claimed.** Derive visit embeddings from (P) and the cover;
translate the chart to the differential of moving rank-one products
and the selected-mark evaluation space; intersect the actual unrestricted
output tests for all outputs; pass to dominance, contact exclusion and
literal GridSpan. This packet does not inhabit any entire PaperInputs field.
The other TWENTYFIVE routes remain distinct obligations.

Source: 406860f29b06ae98dba887dbedf753496ea0803d integrated proof,
TWENTYFIVE fc29f194675232a073a87817aef5ecbf99bffc40,
Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/PROJECTIVE_RECORD.md.

**Replay.** Lean 4.33.1, project mathlib toolchain. Put ContactOpen.lean
(the earlier verified Contact/Open module) and these sources in a flat
directory; construct ContactOpen.olean once using the same toolchain.
From the mathlib checkout, with D the absolute source directory:

    export LEAN_PATH="$D:${LEAN_PATH:-}"
    while read -r m; do
      lake env lean -M2550 -j1 -DwarningAsError=true --root="$D" \
        -o "$D/$m.olean" "$D/$m.lean" || exit 1
    done < "$D/BUILD_ORDER"

**C / checks.** The individual .log files record standard-only axiom
reports from the successful warning-as-error compiles. This is not a
claim of acceptance or external kernel verification.
