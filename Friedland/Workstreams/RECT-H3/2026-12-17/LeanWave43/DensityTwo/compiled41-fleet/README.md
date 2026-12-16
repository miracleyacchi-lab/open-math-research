# Two-axis integer payout and strict H3 grid witnesses

Use the paper's original strict domain \(4\le a\le b<c<(a-1)(b-1)\);
\(s=a-2,L=b+s,R=\lceil abc/(L+c)\rceil,E=ab-R\).
All products and divisions in the tests below are natural, so \(c/l\)
means the floor and subtraction truncates at zero. The conclusion is
`RectangularH3.GridSpan a b c R`, with the original integer box, not a
test of the number of free coefficients. Lean namespace:
`RectangularH3.Wide29.Forest39.Fleet`.

## L: actual terminal theorems

1. `first`: \(E=L+\delta,\ \delta\ge2\), and a width \(h\ge7\)
   with \(\delta h\le L,\ c\le\lfloor c/7\rfloor h,\ c\le(R-c)h\).
2. `fleet`: \(a\ge7,\ E=2L+\delta,\ \delta\ge2\), and a width
   \(h\ge26\) with \(\delta h\le L,\ c\le\lfloor c/26\rfloor h,\ c\le(R-2c)h\).
   `six` uses \(a=6\) and threshold 33 in place of 26 in both tests.
3. `corridor`: \(a\ge40, E=2L+\delta,\ \delta\ge2,\ h\ge27,\
   \delta h\le L,\ c\le(R-2c)h\). Here the room test has been **removed**.
4. `divides`: \(a\ge40, E=2L+\delta,\ \delta\ge2,\ h\ge27,\
   \delta h=L\). Both the room and packet-count tests have been
   **removed**. There is no divisibility assumption on \(a,b,c,R\) separately.

In particular when a≥40 and E=2L+2, even L suffices: take h=L/2≥39.
This last observation is an immediate arithmetic specialization, not a
separate compiled declaration.

All four are sufficient conditions. They do **not** assert that every
admissible dimension meets one of the numerical tests. In particular
they do not construct complete `PaperInputs`.

## Derivation

`fitted` changes the order of a realized local chart and supplies
both physical axes through `Pair39.Dual.perfect_piece`. It checks the
exact seed equality and both side inequalities, so a seed is not a
surrogate for the desired global rank. The common-rank supply theorem
is used with the actual ceiling \(R\), not a separate ceiling for each
side. By `invoice`, a tile of width \(q\) and \(jq+1\) owners is
affordable under the sufficient test \(\delta q\le L\) used here.
In `pay`, put
\[
 k=\min\{\lfloor c/l\rfloor,R-jc\}.
\]
The two capacity inequalities give \(kl\le c\le kh\); positivity of
\(c\) rules out a truncated negative budget. `Offset.batches` joins
the actual free-arm configurations at the common ambient rank with
\(jc+k\le R\) owners. Then `Fits.grid` lifts them to the original
integer grid. No independent genericity of incident points is assumed.

For the second-density first-axis 40 threshold, `enough` uses the
**strict upper ceiling inequality** to get \(c\ge650\) when
\(27\delta\le L\); `roomy` gives
\(c\le27\lfloor c/26\rfloor\).
For the divisibility corollary \(Ec\le RL\) implies
\(\delta c\le(R-2c)L\); since \(L=\delta h\), the packet-count
condition follows by cancellation.

## Reproduction and scope

Use Lean 4.33.1 and the original project Mathlib with the direct modules
and transitive dependencies already built. Verify the direct source files
from the repository root with `sha256sum -c DEPENDENCIES.sha256`, then run
`lean -M4600 -j1 -DwarningAsError=true --root=. -o WideFleet40.olean WideFleet40.lean`
with that project on LEAN_PATH. The log records the compiler and the
printed axiom dependencies. This is not independent fresh-import kernel
verification, an official submission, or acceptance. No experimental
shorter-width chart, splice, or unverified ticket is used in this module.

## Dependency audit

The first line of DEPENDENCIES.sha256 pins the research revision;
the next three direct source hashes were read back at that revision.
DIRECT_OBJECT_SHA256 fingerprints the corresponding local cache files.
PROJECT_CLOSURE.tsv lists 280 project modules in import order with
source and local object digests, and excludes Mathlib/Lean and other
external packages. "present" denotes the local modification-time
check, not a fresh build or independent verification.

Two entries have older object timestamps. For SplitRaw26 the original
successful-build receipt in LeanWave26/Core/AOPFoundations/logs
matches the source and log hashes. For Plateau an alternate local
build has byte-identical source and object hashes and the newer
object timestamp. These cross-checks do not replace a clean rebuild
or independent certification. A lexical scan of these sources found
no proof holes or native_decide; the four occurrences of the token
"axiom" were in comments. The actual dependency audit for the
printed terminals is in WideFleet40.log.
