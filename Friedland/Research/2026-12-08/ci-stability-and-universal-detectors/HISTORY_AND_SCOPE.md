# Historical coverage, source integrity, and scope

2026-12-08 JST. Mathematical source snapshot: repository commit
cf87d7b5a4faa0799cde7c330d4ffd10e7509e4c. The mathematical inputs are pinned
separately in [nu3/SOURCE_MANIFEST.json](nu3/SOURCE_MANIFEST.json). This
audit compares the new full paired nu3 detector with the retained project
history. It does not claim an archive-wide independent reproof or a
complete solution of the assigned Friedland parent.

## 1. Coverage and integrity of the historical audit

The entire [ledger](../../../LEDGER.md) was indexed by section, and its
complete heading and Markdown-destination inventories were examined. At
this snapshot it has 3,215 lines, 329 headings, and 1,148 distinct
Markdown destinations. The foundational parent interface and the
successive actual-detector and odd-square tail chains were read in detail.
The complete [chat catalog](../../../CHAT_ARCHIVE_20261203.md) and
[deduplicated index](../../../DEDUP_RESEARCH_INDEX_20261203.md) were
reconciled against the retained files and the full
[migration path map](../../../../migration/20261203_archive/DEDUPLICATED_PATH_MAP.json).

The coverage has three different meanings:

* **Catalog coverage:** all ledger sections and all archive-index rows
  enter the inventory, rather than only the latest research directory.
* **Byte-integrity coverage:** every indexed canonical Friedland archived
  content was checked against its recorded full SHA-256, Git blob hash,
  and byte length; the chat catalog's Git blobs were also checked.
* **Mathematical comparison:** the relevant actual-map, full-surplus,
  parity, critical-count, and deformation arguments were compared at
  their stated quantifiers. This does not mean that every historical
  computation was rerun, every archived Lean source was compiled, or
  every archived paper proof was independently reconstructed.

| Inventory | Recorded content | Executed result |
|---|---:|---|
| Chat catalog | 41 referenced files | All present; all 41 recorded Git blobs match |
| Friedland deduplicated index | 1,105 canonical rows | All present; recorded abbreviated hashes match |
| Friedland entries in the full migration map | 1,322 original paths resolving to 1,105 canonical contents | Full SHA-256, Git blob, and byte length match; 0 missing and 0 mismatched |
| Full migration map, all projects | 4,680 original paths, 2,818 unique contents | Used for alias resolution; these global counts are not Friedland research counts |

The 1,322 Friedland aliases comprise 714 archived research entries, 594
historical snapshot/check entries, 9 archived Lean-source entries, 3
legacy historical-verification entries, and 2 migration-metadata entries.
Aliases are not independent proofs. Older notes mentioning 1,103 contents
must be distinguished from the current index's 1,105 rows, which include
two migration-metadata contents.

| Source | Bytes | SHA-256 |
|---|---:|---|
| Friedland/LEDGER.md | 1,286,679 | 60f090e0fb6bc1b134ecdf3ec715fc9a45a607a816ce588d28a56f4e0a8978e6 |
| Friedland/CHAT_ARCHIVE_20261203.md | 6,404 | 90b13217a6b7cb65d72eba82165cfed168e09a50ba33d856f4c628650a13146c |
| Friedland/DEDUP_RESEARCH_INDEX_20261203.md | 198,417 | 9bf74eacc76581b86abf4f159b11eb7a9cbae0f7c9773f607370f949cf098352 |
| migration/20261203_archive/DEDUPLICATED_PATH_MAP.json | 3,541,430 | 88c2e197ddc5a3211b9023d0d5e5cb6c6b9cccfee521d892f06627ff2b7c29ed |

## 2. Target and inherited branches

The target is
Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.
Its unchanged source has Git blob
bc73a94c5ea4f7cc354ad490763be63b21276e26. The
[parent interface](../unrestricted-core-deformation-linear-tail/root/PARENT_QUANTIFIERS_AND_GRID.md)
explains the exact quantifiers. Set

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil .
\]

The statement needs exactly this many actual triples, all three original
tangent arms, and factor coordinates in Fin(2am²+1) fixed before the
universally quantified complex target tensor. Extra points, a selected
conormal sector, or arbitrary replacement matrices do not satisfy that
interface. Generic rank is also distinct from the maximum rank of all
tensors. The parent's hypotheses and excluded formats remain in force.

The early ledger F001–F020 entries separate conditional seven-slice
closures, finite seeds, even-width and rectangle results, and the
integer-grid reduction. The grid argument converts an existing nonzero
original tangent minor into bounded factors; it does not construct a
missing full-rank witness. December 2–6 branches develop Gale/Cauchy
interpolation, marked cores, source/receiver routing, polynomial modules,
Pluecker coordinates, mixed jets, and Borel reductions. Many are
auxiliary criteria or explicit method barriers, not complete odd-square
theorems.

The December 7–8 history also retains the even-axis work and separate
small odd closures at 7, 9, 11, and 13. These remain inherited results at
their documented paper/certificate scope; they are not newly solved
cases of this continuation. No unaccepted external PR is silently used
as an established dependency. The public literature comparison is in
[LITERATURE_AUDIT.md](LITERATURE_AUDIT.md).

## 3. The preceding odd-square tails

Here \(a=2s+1\) is odd. A both-parity tail covers every integer width
above its threshold. A one-parity tail plus some opposite-parity
intervals is a different statement.

| Stage and source | Relevant result | Scope retained |
|---|---|---|
| [Assigned width-one/Schur continuation](../../2026-12-07/assigned-odd-width-one-and-schur/odd_cont_20261207/PROOF.md) | Both parities, \(a\ge7\), \(m\ge(a-2)(a(a-2)-1)/2\) | Cubic sufficient tail at exact critical count |
| [Multi-triple odd core](../../2026-12-07/multi-triple-odd-core/PROOF.md) | Private-triple quadratic tail for one parity, gate \(10k\le3a-1\) | Its extra bridge does not give a uniform quadratic both-parity tail |
| [Odd hyperplane](../../2026-12-07/odd-hyperplane-eleven-thirteen-closure/odd_anchor/PROOF.md), [11 closure](../../2026-12-07/odd-hyperplane-eleven-thirteen-closure/eleven_closure/PROOF.md), [13 closure](../../2026-12-07/odd-hyperplane-eleven-thirteen-closure/thirteen_closure/PROOF.md) | Separate small all-width cases; actual nu3 family span | The \(q\ge Z-2\) statement is not the full stack formula \(\min(3q,Z)\) |
| [Borel six-plane stacking](../../2026-12-07/borel-six-plane-uniform-stacking/PROOF.md) | Both parities, odd \(a\ge13\), \(m\ge2\lceil(a(a-2)^2-3(a-2))/12\rceil\); full nu3 stacking in its stated residue family | Leading order \(a^3/6\); its own prior-work correction identifies overlap with the earlier nu1/private-triple result |
| [Adaptive surplus](../../2026-12-07/adaptive-surplus-quadratic-tail/PROOF.md) | Both parities, odd \(a\ge13\), simple \(m\ge3a^2\), sharper leading coefficient \(5/2\) | Actual slice gates remain part of the detector theorem |
| [Compressed surplus](../compressed-surplus-and-intermediate-triples/PROOF.md) | Both parities, odd \(a\ge17\), \(m\ge\lceil3a^2/2\rceil\) | Its separate intermediate-triple statement is not general mixed-arm injectivity |
| [Efficient shared marks](../efficient-shared-marks-coefficient-one-tail/PROOF.md) | Both-parity \(a^2+\sqrt{7/2}\,a^{3/2}+O(a)\), odd \(a\ge17\) | Full ordinary nu3 detector for \(0<\gamma\le s-3\), with then-used restricted-core gates |
| [Maximal reserve and pooling](../maximal-reserve-boundaries-and-hyperplane-pooling/PROOF.md) | Boundary widths and finite bands near \(a^2\) | A \(\rho\)-row detector is not automatically full \(\gamma\)-row detection when \(\rho<\gamma\) |
| [Unrestricted deformation](../unrestricted-core-deformation-linear-tail/bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md) and [maximal-surplus corollary](../unrestricted-core-deformation-linear-tail/bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md) | Both-parity \(a^2+O(a)\); exact \(M_*\) below; sufficient \(m\ge\lceil a^2+9a/2+64\rceil\) for odd \(a\ge49\) | Proper relative Grassmannian projection removes restricted-core gates; the corollary uses completed maximal-star and one-overflow inputs |
| [Square-root surplus](../square-root-surplus-and-current-work-comparison/root/SQRT_TAIL_AND_BORDER_BANDS.md) | One-parity \(a^2-\sqrt2\,a^{3/2}+O(a)\) and explicit opposite-parity bands | Keeps the older full both-parity tail |
| [Linear surplus detector](../linear-surplus-and-attainable-kernel-jets/ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md) and [critical tail](../linear-surplus-and-attainable-kernel-jets/root/LINEAR_CRITICAL_TAIL.md) | Odd \(a\ge97\), full nu1 cap \(5\gamma\le3a\), one-parity \(5a^2/6+O(a)\) | Other parity only at critical increment \(s+1\), in specified bands, or under the older nu3 theorem |

The preceding full uniform both-parity tail therefore has leading
coefficient one. The later coefficient \(5/6\) applies to one parity
and extra intervals. It does not subsume a full both-parity \(9/10\)
tail by a comparison of the numerical coefficients alone.

## 4. What the predecessor already proved for actual paired nu3 maps

The latest predecessor already contains the
[nonzero-tail paired reduction](../linear-surplus-and-attainable-kernel-jets/nu3/NONZERO_TAIL_PAIRED_REDUCTION.md)
and [geometric scalar receivers](../linear-surplus-and-attainable-kernel-jets/nu3/GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md).
They use actual nonzero E-tails

\[
Y_E=t^2,\quad Z_E=t^{s+2},\quad
p_0+D^{s+1}p_1-D^3q_0-D^2q_1=-g(F),
\quad P=[X;XD],\quad Q=[X;XD^2].
\]

The five-, seven-, and nine-slice receiver blocks and the four-slice
block already give homogeneous and selected monomial-response results
through \(\gamma\le(5a-20)/9\). The predecessor explicitly leaves
high-projection interpolation overflow unresolved.

Accordingly, \(9\gamma\le5a-128\) is **not a numerically larger
component cap**. The new advance is full universal detection: every
\(\gamma\)-plane in the entire actual core conormal is detected by some
actual head on one fixed mixed tuple, including the formerly missing
high-projection case. The head may depend on the plane. The ordinary
\(\gamma\le s-3\) range is inherited.

The [new proof](nu3/FULL_PAIRED_NU3_CAP.md) retains the mixed stripe
corrections

\[
q_0,\quad D^2q_0+b\lambda_0,\quad
q_1,\quad D^2q_1+b\lambda_1,\qquad
b=\operatorname{diag}(c(t_i))\alpha_0.
\]

Removing these terms changes the actual map. The sparse-root support
estimate using \(B^2-X(1-X)A^2\) is part of the new high-projection
argument; homogeneous block injection alone does not provide it.

This comparison establishes non-subsumption by the explicit preceding
uniform detector/tail chain. It is not a literature-priority claim and
does not assert that every newly covered individual finite format was
absent from every earlier isolated certificate.

## 5. Exact old/new thresholds: retain their union

For \(\nu\in\{1,3\}\) define

\[
h_\nu=(a-2+\nu)/2,\qquad
Z_\nu(g)=ah_\nu^2-\frac{a\nu+g}{4}(a+2h_\nu-2),\qquad
M_\nu(g)=h_\nu+2\left\lceil Z_\nu(g)/g\right\rceil.
\]

Use positive \(g\equiv-a\nu\pmod4\). The old exact published
both-parity sufficient threshold, from the maximal-surplus corollary, is

\[
G_{3,\mathrm{old}}=\max\{g>0:g\le s-3,\ g\equiv a\pmod4\},
\qquad M_{\mathrm{old}}=M_1(G_{3,\mathrm{old}}+2).
\]

The new tail uses

\[
G_1=4\lfloor2a/5\rfloor-a,\qquad
G_{3,\mathrm{new}}=4\lfloor(8a-32)/9\rfloor-3a,
\qquad T_{\mathrm{new}}=\max\{M_1(G_1),M_3(G_{3,\mathrm{new}})\}.
\]

These are exact sufficient thresholds, not claims of optimality over
the union of all historical finite bands. Direct integer evaluation gives:

| \(a\) | Old \(G_3\) | New \(G_3\) | Old \(M_{\rm old}\), both parities | New \(M_1(G_1)\) | New \(M_3(G_3)\) | New \(T_{\rm new}\) | Retained minimum |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 257 | 125 | 125 | 65,666 | 55,210 | 66,719 | 66,719 | 65,666 |
| 259 | 123 | 127 | 68,299 | 55,777 | 67,222 | 67,222 | 67,222 |
| 301 | 145 | 153 | 91,382 | 75,018 | 87,791 | 87,791 | 87,791 |
| 501 | 245 | 261 | 252,280 | 208,362 | 238,735 | 238,735 | 238,735 |
| 1,001 | 497 | 541 | 1,000,502 | 833,390 | 922,791 | 922,791 | 922,791 |
| 10,001 | 4,997 | 5,541 | 100,005,002 | 83,333,890 | 90,222,397 | 90,222,397 | 90,222,397 |

**There is no threshold improvement at \(a=257\):** both nu3 caps are
125, and the older both-parity start 65,666 is smaller than 66,719.
Claiming a strict improvement for every \(a\ge257\) would be false.
The earlier width-one bridge must be retained.

The combined result contains every width

\[
m\ge\min\{M_{\mathrm{old}}(a),T_{\mathrm{new}}(a)\},
\]

as well as the entire older one-parity tail, all earlier opposite-parity
bands, the small-dimension closures, and any separately proved finite
formats. The new simple uniform bound does not replace this union.
The full uniform both-parity leading coefficient improves from one to
\(9/10\), while the inherited \(5/6\) coefficient continues to give
stronger coverage for its own parity.

A concrete example identifies the missing old nu3 case. At \(a=1001\),
\(m=922791\), one has \(s=500\), opposite parity \(m\equiv s+1\),
nu3 remainder 541, and

\[
R_a(m)-R_a(m-1)=500=s.
\]

Thus this width is outside the old direct nu3 cap 497 and outside the
larger-increment \(s+1\) bridge of the preceding linear-tail theorem,
but inside the new cap. This diagnoses the gap in that explicit prior
chain, without claiming an exhaustive exclusion of isolated historical
finite-format constructions.

## 6. Relation to the concurrent dual mixed exterior work

The [dual mixed exterior proof](../dual-mixed-exterior/PROOF.md) treats
actual mixed maps by a different criterion. For actual maps
\(M_g(x_g):W_g\to H\) and quotas \(d_g\), form
\(V=\bigotimes_g\bigwedge^{d_g}W_g\). Universal quota detection means
the Segre-Pluecker variety \(\prod_g\operatorname{Gr}(d_g,W_g)\)
avoids the projective common kernel of the exterior maps \(L_x\).
Full column rank of a finite evaluation stack is sufficient, not
necessary.

Its actual format \((a,m,r)=(11,12,48)\) has split \(3+3+3+2\),
quotas \((2,2,2,16)\), and target dimension 22. Genuine two-dimensional
conormal jumps in one, two, or three triple groups produce the documented
exterior ranks 6, 36, and 216 at the stated two primes. Universal quota
detection is possible although full special-source dimensions 24, 26,
and 28 exceed 22. The raw-pivot enlarged-kernel argument transfers the
certificate without assuming constant true-kernel dimension.

This is relevant to actual mixed-arm problems. The source nevertheless
leaves unproved a uniform actual witness for
\(a=6u+5,\ m=a+1,\ r=12(u+1)^2\). Its known-format certificate and
general criterion do not prove the present all-dimensional high-width
nu3 theorem; the high-width tail does not settle that near-diagonal
profile. The two branches coexist. The known \(a=11\) format must not
be counted again as new original-case coverage.

The committed condensed proof inspected here has SHA-256
3d3c6bc90ef02942bb82fd95c668f11683cc398c45fb13a3974ccacde9db5af8,
Git blob f07d0e6fb0da986af8d52ddae4a0f0b0af3fa249. Its header cites
03dc63592222ec2e736a65e5305c20154443692417b222995b6107504b99447e
for a full local proof. These identify distinct artifacts; the header's
full-proof hash is not the hash of the committed condensed text.

## 7. Verification boundary and remaining obligations

The substantive Lean norm component establishes over any field

\[
A\ne0\ \text{or}\ B\ne0
\quad\Longrightarrow\quad B^2-X(1-X)A^2\ne0.
\]

It uses the odd/even contradiction for root multiplicities at zero.
Its evaluation corollary assumes \(t^a+t-1=0\), \(2L=a+1\), and
\(t^LA(t)+B(t)=0\). Its finite-root corollaries give the bound
\(\max(2\deg B,2\deg A+2)\), and \(2d\) when both degrees are
below \(d\). The five theorem statements compiled with the pinned Lean
toolchain, warnings treated as errors, and only the allowlisted axioms
propext, Classical.choice, and Quot.sound. The strict Lake build and
kernel replay of this individual active module also passed after its
module/root registration. Full-project results are tracked separately
in the PR's exact-commit CI evidence; this is not a local full-project
build claim.

This formalizes an algebraic component of the support argument. It does
not formalize the whole actual-factor construction, Borel reduction,
relative-Grassmannian transfer, or original bounded square parent.
Arithmetic controls, literal rank checks, Lean component verification,
and paper geometry retain their separate scopes. The
[exact tail note](EXACT_BOTH_PARITY_TAIL.md) names the geometric input;
the [independent audit](INDEPENDENT_MATHEMATICAL_AUDIT.md) records its
review. The current paper-proof reviews report passage; that is distinct
from a complete geometric Lean theorem.

Even with this tail, smaller widths for unbounded odd \(a\) remain
outside the stated union. The uniform mixed-arm problems in the parallel
branches remain distinct obligations. Archival integrity and stable CI
do not change these mathematical boundaries.

### Critical inherited-source fingerprints

| Input | SHA-256 |
|---|---|
| Paired nonzero-tail reduction | c9036c148a88bd558b2856bc9d6e9ea055bd0f4f06302c228606124b75319252 |
| Geometric paired scalar receivers | 2b8e3393ef0926b102d82ee8b4267fcf938ab21513e9c765a25ca9eb610f106f |
| Linear-surplus universal nu1 detector | 8b800b1d2e90d8be0b6f632a740c5cc59a79c48e545e0ac0066f434bb079c9ef |
| Unrestricted-core openness transfer | 3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24 |
| Efficient star and full nu3 detectors | 2effd3cd29ca44f8fef5c39f70ff639d5369d3a1d65a7aa0fe0d8f8039552f57 |
| Preceding linear critical tail | 8652977e170c8fc176a722b74412bd2713afc76aaf4a8554d6d8308dc932b4fe |

Exact paths and additional Git blobs are retained in the linked
manifests and predecessor notes.
