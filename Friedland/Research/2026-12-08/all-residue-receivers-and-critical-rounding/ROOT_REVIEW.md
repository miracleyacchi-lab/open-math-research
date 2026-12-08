# Root mathematical and provenance review

2026-12-08 JST. Internal mathematical review, not external peer review,
Lean verification, or official acceptance.

## Fixed mathematical targets

| Target | SHA-256 |
|---|---|
| Pooling and growth | 9d0a81d1360dc2787af75d9df7e344176224a5fc011c37264d91cffcf3504854 |
| Uniform anchors | 4980ecaefc422d41b8d68720ce5dbc44237942cf05720748a7e991fd014c8ce1 |
| General residue synthesis | 6f09cec363c1556b099e182d557ace32d3ba89ba25745359721b18f9122b66a8 |
| Critical arithmetic | 3b18ac69c48161356b96678085db508ef83e2e124be42266bd0ec4bb6bc9f883 |
| Exact remaining mixed map | 0d0a77146584a3dfdffb6c6eae69becc4232292a485136b27e5524d0d764afc1 |
| Excluded smallest seed | 4b6657126ab2d9e7b4af00bd6f207c6066349e8e0e476ff90c85778d312cef4f |

The root read the complete final anchor, pooling, residue, and arithmetic
proofs, checking actual tangent equations and ranges. The literature
reviewer independently reviewed the first three at these hashes; the
uniform-proof reviewer checked the remaining-map note. Reviews are retained.

## Local geometry

The root checked the pooling dimension count
\(18b-9(b+7)-6(3n+s-9)=3s+9H\), its B decomposition for all
\(n,H\), and the SAME extra-pair variables on all three C2 packets.
The C3 packet count is \(2+(n-1)+(4-s)+2H=2b-3n-s-1\).
Free C3 has a direct reduction to a known perfect AOP leaf, so its use
does not depend exclusively on the separate F061 proof.

For the anchor, both growth increments and all residues of \(n-2\)
and \(b-2n-s-2\) were checked, as was placing perfect growth probes
before the finite anchor floor/ceiling sequence. The unrestricted
first-factor parameter space is used for the common open; the conic
specialization of one witness is not an accidental global constraint.

For the final C decomposition, the root checked the unique \(c_A\)
modulo three, \(0\le a_2\le n-1\), \(3\mid a_2\), and that an
occurring pooled block forces \(n\ge4\).
Each local signed dimension is \(D_J=c_J(3b-t)-k_J(b+1)\).
The anchor minimum is \(sn+(s+1)(s+3)>0\); other components are
nonnegative and divisible by three. Their sum is exactly
\(3bc-t(b+c+1)\). The all-E argument does not independently round
each local probe count.

## Critical arithmetic and remaining map

The root checked the critical-rank bounds and parity estimates for both
floor and ceiling counts; both endpoint costs; all intervals of
\(F_a(\theta)\); the uniform ceiling-sum loss; and the perfect family
giving the asymptotic coefficient \(1/3\).

The root independently checked
\(\gcd(a,r)=a/\gcd(a,m-1)\) at perfect budgets and the required
block-dimension divisibility. The perfect-width divisor criterion,
near-perfect thresholds, and four affine integer intervals were also
checked. The obstructing family is explicitly a short-axis architecture
obstruction; its existing long-axis solution is credited.

For mixed labels the numerical identity is
\(\delta=kL-\sigma+O\). The separate note derives the literal map
into \(y_\ell^\perp\oplus z_\ell^\perp\) and identifies its kernel
with the original conormal. Identities are pointwise; local dimension
equalities hold on their proved generic opens. No injectivity follows
merely from dimensions or separate local minors.

## Exact certificate review

The root inspected the author generator and independent scalar
reconstruction: actual outer-product columns, index bounds, thresholds,
and determinant comparisons. The independent reviewer reconstructed
54 accepted anchors at 144 threshold minors modulo 1009, all 12 accepted
growth matrices, and both pooling minors. The accepted same-configuration
records at both primes give 136 fixed source identities.

A final end-to-end replay from the compact repository package repeats
these checks to verify that no omitted scratch certificate is needed.
It writes only into a fresh external directory. The root separately
reconstructed the excluded \((3,5,3)\) four-mark,
three-probe seed's 44-by-44 minor: determinant 349 modulo 1009.
The symbolic upper bound was checked: four own columns are skew lines
after identifying the projective frames; the fifth is skew(3) plus
symmetric(2). Contracting three probe outputs with their third vectors
gives three functionals on the symmetric two-space, hence a row
dependence. Together with the minor this proves generic corank one.
It is not a dependency of the n>=2 theorem.

An initial diagnostic used the newer threshold_records JSON key on
this older file, which uses prefixes. It made no edit and performed no
rank test. The final independent checker uses the actual saved schema.

## Primary sources and preservation

The root reopened Friedland arXiv:0805.3777v5, Conjectures 5.1--5.2;
Abo--Ottaviani--Peterson arXiv:math/0607191v3, Proposition 3.17; and
Bruzda--Friedland--Życzkowski arXiv:1912.06854v4, Conjecture 4.12
and Section 4.5. The last is a status survey, not a replacement proof
of local maximal rank.

Jagiełła--Jelisiejew arXiv:2604.24879v3 (2026-09-19), especially
Lemma 4.22, was also opened. Expected concise-secant dimension does
not eliminate the separate generic-finiteness requirement for its
map to the ordinary secant space. It does not provide the missing
mixed partial-tangent rank.

Prior fixed reviews are inherited and current dependencies are pinned.
This is not an assertion of exhaustive worldwide literature coverage.
Interim integration baseline was b50de60f3b95141beaadf6af71bd980e5df81720.
The intervening ten paths were checked for scope; new Friedland
compact-recovery files and storage guidance change preservation
practice, not the proof dependencies. Existing ledger content and
concurrent other-problem work are preserved.

The final grid-review checkpoint is
74fc395d001a2b7211181d133571c20a8bfad6ee. The root read the complete
new reciprocal-rational-grid proof, verification text and arithmetic
Lean source. Its certified n=5 square line m=2a+1 complements the
independent gate: (a,m)=(11,23) is covered by that grid but has
C*=107>r=106. Its general rational-density reduction is explicitly
conditional on finite bases and does not close all assigned formats.
The new numerical certificates were not replayed in this turn.

Main receives compact sources, indices and summaries. The 184 raw
records are kept in two separate archive formats, independently
materialized and checked against all member hashes. The accepted
136 certificates are also regenerable from the preserved generators.

A later normal push race was integrated by rebasing the unpublished commit
onto 04cf298c7171c87a65d546936aca08bded4ac220. Its two new H1 reconstruction
files do not change current theorem inputs. The new README was read and
the generator identity recorded; neither was executed here. Its candidate
status is preserved without asserting restored or accepted H1 proofs.
