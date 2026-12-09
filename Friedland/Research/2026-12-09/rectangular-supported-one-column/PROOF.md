# Supported one-column rectangular tangent growth (2026-12-09)

**Status:** Rigorous paper lemma plus exact finite controls; no original-conjecture proof, no Lean/official verification; no novelty claim.

Let \(\mathrm{Spans}(a,b,c,r)\) mean that \(r\) actual complex rank-one triples span the full \(a\times b\times c\) space via all three tangent arms. Fix \(0\le q\le\min(a,b)\), assume \(\mathrm{Spans}(a,b,c,r)\), and consider ONLY the supported extension obtained by padding the old \(r\) third factors with a zero coordinate and adding \(q\) new points whose third factors are exactly the new coordinate vector.

**Theorem:** An actual full-span supported extension in \((a,b,c+1)\) exists if and only if \(r\ge(a-q)(b-q)\).

*Necessity:* On the new final \(a\times b\) matrix slice, the old points contribute at most \(r\) rank-one matrices \(x_i y_i^T\). The new pure-column points contribute the matrix-rank-\(\le q\) tangent image, at most \(q(a+b-q)=ab-(a-q)(b-q)\) dimensional. Therefore full new-slice rank demands \(r\ge(a-q)(b-q)\).

*Sufficiency:* Choose independent new pairs \(x'_j=e_j,y'_j=f_j\). Their matrix tangents span all entries whose row or column index is \(<q\); the complementary quotient has dimension \((a-q)(b-q)\). Requiring the old projected \(x_i y_i^T\) to span this quotient is a nonempty Zariski-open condition when \(r\) exceeds its dimension, by explicit coordinate pairs. The old original three-arm full-rank condition is also a nonempty Zariski-open on the SAME old factor parameters. The irreducible affine parameter space makes the intersection nonempty. The original tangent columns restricted to old third-factor directions solve the old block without producing last-slice output; old third-arm-new-coordinate and new first/second-arm columns then solve the last slice without affecting the old block. Thus the full true tangent map is onto. A nonzero polynomial minor yields official bounded integer factors by the already proved product-grid argument.

**All-dimensional no-go for naive square-to-rectangle:** For every \(m\ge4\),
\(R(4,m,m)=2m-1\), \(R(4,m,m+1)=2m\), and hence \(q=1\). The supported extension demands \(2m-1\ge3(m-1)\), false with projected defect at least \(m-2\). This is an obstruction to a special zero-padded architecture, **not** a tensor-rank counterexample and not a barrier to mixed-coordinate constructions.

**Positive actual-factor finite control:** \((a,b,c;r,q)=(3,4,5;6,1)\) satisfies equality. Using a fixed deterministic GF(101) seed, actual full original three-arm matrices of rank 60/60 at (3,4,5) and 72/72 at the supported (3,4,6) extension were checked on the SAME six old triples, plus one pure-column point. The all-\(m\) algebraic theorem is proved above, not by the scan.

**Next step:** derive an exact common-factor Schur-complement criterion for a genuinely mixed new-column extension that preserves critical \(r=\lceil abc/(a+b+c-2)\rceil\), and use it on official R2.H2/R2.H3/R3.H3. This lemma identifies precisely why simply padding a complete square witness does not prove all adjacent rectangles.

Sources: [official R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R2.lean), [official R2.H4 growth proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R2.H4.lean).