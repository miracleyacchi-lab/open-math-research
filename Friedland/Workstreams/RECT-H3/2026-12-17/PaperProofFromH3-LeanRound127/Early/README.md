# Early row: unconditional even diagonal, reused on its critical plateau

EarlyDiagonal127.lean derives the actual GridSpan a b (L a b) witness whenever \(a,b\ge4\) and either of the first two axes is even. No local rank, geometric genericity, witness-oracle, or finite proof callback occurs in that statement. The proof instantiates the archived genuine matched-slice construction. This is the even-axis input for [BOUNDARY](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-15/diagonal-threshold-and-larger-defect-free-band/BOUNDARY.md), not its odd-by-odd argument. For \(a=2k,\ d=L(2k,b)\) and \(r=bk\), the exact budget is
\[
 (2k-k)(d-k)-k^2=bk-2k.
\]
Indeed \(d-k+2=b+k\). Use \(b\) slices containing \(k\) points each with the other dimensions \(2k,d\), then swap the first two coordinates. The critical ceiling is \(bk\) because \(2kb\,d=(2d)(bk)\). The other parity is the same argument after exchanging the first two axes. No positive gap, unrelated third-budget theorem, or inclusive upper endpoint is used.

The theorem early_even_diagonal_grid127 extends this **actual** witness downward in \(c\), only when the critical rank is unchanged and the first two axes are fixed. It substitutes the existing bounded grid into the complex tangent map, projects, and applies the original bounded-grid transfer again at the smaller format. The smaller grid is never assumed to contain all old coordinates. For orientation, writing \(r=ab/2\) and \(j=L-c\ge0\), the rank equality is equivalent to the strict inequality \(j(r+1)<2L\): the upper ceiling inequality already follows from \(c\le L\), and the lower is \((r-1)L<(r+1)c\). The Lean export uses the actual equality, not this separate arithmetic test.

EarlyScope127.lean removes exactly these hits from the paper order. The original cap is carried into the reduced scope, so carve-outs cannot reopen an obligation on a shorter member of an already removed critical plateau. The early direct callback equivalence has no Middle input; the whole official-statement equivalence still takes the genuinely separate Middle interface and the residual paper rows. It does not prove the odd–odd diagonal, any uncovered short axis, the four positive gaps, or unrestricted official H3.

## Reproduction

Both modules use existing compiled dependencies fixed at the roadmap pin 76144e330; source identities are in SOURCES.tsv. Run ./run.sh EarlyDiagonal127 EarlyScope127 against the prebuilt recovery environment. Compilation uses -j1, warningAsError=true, 3350 MiB cap, and a 210s command timeout. Every build and per-module kernel replay holds the shared Lean lock after checking MemAvailable ≥ 4,450,000 KiB. The legacy archive and GitHub were not modified. This is local verified reuse, not the official checker or a clean transitive rebuild.

### Verified execution

| Module | Strict Lean elapsed / peak | Per-module replay elapsed / peak |
|---|---|---|
| EarlyDiagonal127 | 3.701 s / 3,054,988 KiB | 11.264 s / 2,668,812 KiB |
| EarlyScope127 | 3.228 s / 3,208,776 KiB | 11.276 s / 2,832,508 KiB |

Both exit 0. Every exported declaration has only propext, Classical.choice, and Quot.sound. SHA256SUMS contains publishable source, provenance, and receipts; the local object files are cache-only.
