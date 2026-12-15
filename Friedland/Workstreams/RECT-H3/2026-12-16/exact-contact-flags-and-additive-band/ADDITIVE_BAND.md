# All widths outside an additive long-third band

**M.** Let the strict H3 parameters be \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(r=R=\lceil abc/(L+c)\rceil\), \(E=ab-r\), \(Q=E/L\). For all sufficiently large \(a\) (an absolute threshold), the actual critical tangent matrix has rank \(abc\) whenever
\[
                     c-L\ge 1000(a+b/a).
\]
No aspect or support condition is required. The constant is not optimized. This is a genuinely additive condition: along every possible asymptotic residual sequence \(b/a\to\infty\) and \((a+b/a)/L\to0\). In particular for each fixed \(\varepsilon>0\) this proves every strict \(c\ge(1+\varepsilon)L\) for sufficiently large \(a\) depending on \(\varepsilon\), with no constraint on \(b\). For the last conclusion when \(b/a\) stays bounded, use the pinned quadratic-aspect theorem.

The proof in fact only uses the two gates $D\ge200a$ and $QD\ge200L$ after the bounded-ratio and bounded-aspect reductions. To see the displayed additive condition implies these along a putative residual sequence, let $D_{\min}=1000b/a$ and use $L/b\to1$. The floor identity and the strict precritical upper bound on $c$ give
\[
 \frac{QD}{L}\ge\frac{ab}{L}\frac{D}{2L+D}-\frac{D}{L^2}
 \ge\frac{ab}{L}\frac{D_{\min}}{2L+D_{\min}}-o(1)=500+o(1).
\]
Here $D/L^2=O(a/b)=o(1)$. The two-gate formulation is retained only as a sufficient criterion at large $a$.

## Reduction and both-support dimension bounds

Suppose a counterexample sequence with \(a\to\infty\). By [matched-graph expansion](MATCHED_GRAPHS.md) we can assume \(Q>a/1000\), and by the pinned quadratic-aspect theorem \(b/a\to\infty\). Put \(D=c-L\), \(A=a-1\), \(B=b-1\), \(K=\lceil E/B\rceil\le a\), and retain the exact contact notation of [EXACT_CONTACT_FLAG.md](EXACT_CONTACT_FLAG.md): \(p_Z=E-H,\ g=p_Z-w,\ m+w+j=L,\ n=\dim\pi_1J_i\). Thus \(n\le A\), \(w>0\). Since \(c>L\), \(Q\le ab/(2L)\le a/2\). Asymptotically both \(E/(ab)\) and \(r/(ab)\) are bounded below (use \(Q>a/1000,\ L/b\to1,\ r>ab/2\)), so the full-spark theorem below is applicable.

For \(m\le B-K+2\) the exact contact inequality, with loss \(\delta=0\), gives
\[
 H\le Qm\left(1+\frac{w}{QD}\right),\qquad
 p_Z\ge Qw\left(1-\frac{m}{QD}\right).
\]
For the second inequality use \(E=QL\) and subtract the upper bound \(H\le Qm+(w-Qj)m/(D+j)\) from \(E\), keeping \(Qj\ge0\). For \(m>B-K+2\) use the pinned original contact inequality \(g(m-n)\le rm-\nu-\sigma-(c-w)H\). Substitute \(g=E-H-w,\ r=cQ+\sigma/L\) and discard the nonpositive excess \(-\nu-\sigma(1-m/L)\). This gives
\[
 (D+j+n)H\le QDm+wm+(E-w)n,
\]
hence
\[
 H\le Qm\left(1+\frac{w}{QD}+\frac{Ln}{mD}\right),\qquad
 p_Z\ge Qw\left(1-\frac{n+m/Q}{D}\right).
\]
For the last inequality subtract from \((D+j+n)E\): the lower bound on \((D+j+n)p_Z\) is \(Q(Dw+cj)-wm+wn\ge Qw(D+j-m/Q)\). In this second case \(m\ge b-a\ge b/2\) eventually. Since \(L/b\to1\), \(Q>a/1000\) and the displayed hypothesis on \(D\), the two gates give the uniform bounds
\[
                      H\le1.021\,Qm,\qquad p_Z\ge .990\,Qw .
\]
Indeed $w/(QD),m/(QD)\le .005$, $n/D\le .005$, and $Ln/(mD)\le .015$ in the near-full-contact case.

## Contradiction for large contacts

Let \(q=\lfloor E/B\rfloor\sim Q\). Split the quotient into \(\lfloor q/4\rfloor\) pairs of \(B\)-blocks, \(q-2\lfloor q/4\rfloor-2\) single \(B\)-blocks, and one last block of dimension \(2B+(E-qB)\). Use the simultaneous genuine radial quotient of MATCHED_GRAPHS.md, with five generic \(B\)-planes in each pair, one in each single block, and sixteen in the final block. The first-row cost is at most \(q+3\lfloor q/4\rfloor+51\le a\) for sufficiently large \(a\) since \(q/a\le 1/2+o(1)\).

By generic symmetry \(M=\dim(S\cap U_i)\) is the same for all actual labels. The contact preimage projects isomorphically to \(S\cap U_i\) along its pure second part, so \(M\ge m-A\) and \(z=B-M\le w\). For \(m>100a\), \(M>.99m\). The closed-incidence specialization and dimension tests of MATCHED_GRAPHS.md apply. In a pair the local candidate plane has dimension at least \(2M+\min(M,z)/5\). If \(M\le B/2\), summing the independent block intersections yields \(H\ge(1.05-o(1))QM\ge(1.0395-o(1))Qm\), a contradiction. If \(M>B/2\), last-block codimension is at most \(2z\), so summing codimensions yields \(p_Z\le(.95+o(1))Qz\le(.95+o(1))Qw\), also impossible.

## Contradiction for small contacts

Now \(m\le100a\) and therefore \(m\le B-K+2\) eventually. Put \(\rho=20m=O(a)\). Its choice allows \(H+\rho\le a(m+j)\) because \(Q\le a/2\) and \(H\le1.021Qm\). The selection and correction argument in [GOLDEN_RATIO.md](GOLDEN_RATIO.md), §1, requires only this availability, the disjoint small second directions (each local size is \(O(a)<b-a\)), and the genuine contact spaces, all of which hold. Select \(a\) labels with \(H+\rho\) directions in their \(B_i\); keep a projected basis and \(\rho\) extra directions. The rank symmetry of the outside radial coefficient maps gives a full-spark outer code of dimension \(\rho\). The moving-subspace correction and projection from \(V\) to \(V/S\) give the upper bound
\[
      \dim\sum_{i\ \mathrm{outside}}\alpha_i\otimes U_i
               \le (H+\rho)w+\rho H .
\]
Dividing by \(\rho E\) gives at most \(1.021/20+o(1)\): use \(w\le L\), \(w/E\le1/Q\to0\), \(H/E=O(m/b)=o(1)\). This contradicts the independent full-spark lower bound \((1-o(1))\rho E/6\) in [OUTER_CODE.md](OUTER_CODE.md). Thus all possible contact sizes in this band are eliminated, for both support types. The full literal tangent minor of degree at most \(2abc\) yields the prescribed integer-grid witness by coordinatewise interpolation. No finite numerical check is used.
