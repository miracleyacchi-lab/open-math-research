# Multiple broadcasts above the half-residual threshold

**M.** In the preceding private-broadcast notation let \(n=a-2\ge3,\ N=b-1\ge3n,\ E=2b-1,\ \mu=2c-r-n^2\), and \(n/2<\mu\le n\). Suppose \(\mu\) components admit integers \(d_i\in\{1,2\}\) and \(1\le\lambda_i\le n\) with
\[
 \sum d_i=n,\quad\sum\lambda_i=n+1,\quad
 \lambda_i\equiv d_i(n-N)+1\pmod2,\qquad
 d_i(N-n)+(2n+1)\lambda_i\ \ge\ 2N+1.                    \tag{2}
\]
Then the true critical tangent sum is full. **In particular** this covers every such format with \(2\mu-n=1\), without a separate arithmetic gate. This is a different route from counting integer roots: one tall group actually broadcasts to many simultaneous targets, and we check the shared extension.

## Componentwise construction of a genuine joint derivative

Keep all \(N\) short groups and their cyclic arrows from the preceding proof, but now allow each of the \(n\) moving tall pivots \(p_i\) to send an arbitrary linear combination of short coordinates. Let \(0\) denote the stationary owner, and \(L_i=\sum_j\gamma_{ij}F_j\) the sum of the short forms weighted by the \(i\)-th move. The common extension must satisfy
\[
 Gz_0=0,\quad x_0^t G=0,\quad
 x_i^t G=x_i^t L_i,\quad Gz_i=L_i z_i
\]
for the tall pivots, where \(x_i,z_i\) abbreviate their marks, and all forms vanish radially. All these equalities are on the literal marked tangent space. In a third-coordinate component, tests involving a single third mark are taken only for the labels in that component; covector equalities are restricted to its coordinate summand.

Use the disjoint RS components of the previous proof with \(s=1\) in each, \(d_i\) labels per short group and \(\lambda_i\) tall labels. If one count equals \(n\), place the stationary owner there; otherwise place it anywhere. In each component at least one moving pivot has its own mark outside it. Work in one component, suppress subscripts on \(d,\lambda\), and choose such an outside pivot \(p\) as carrier. There are \(m=dN+\lambda\) marks, the coordinate dimension is \(C=(m+nd+1)/2\), \(h=m-C\), and all short solutions are lines after radial and window-root conditions as proved before. We can choose a different carrier and different moves to witness each separate component: injectivity in one component is a nonempty open on the common irreducible parameter space of first marks, nodes and move coefficients. Finitely many such opens intersect. This point is important: the final weights \(\gamma_{ij}\) are shared by all components.

For this one witness allocate distinct recipients among the pivots, each to exactly one pivot with weight one. Allocate at most \(\lambda\) to each noncarrier, leaving at most \(h+\lambda\) recipients for the carrier. This is possible by (2), since \(N\le h+n\lambda\). Fewer recipients can simply use initial subsets of the slots below. Every marked tall pivot in the component is a noncarrier.

## Killing the noncarrier slots without double-counting a source

For a noncarrier \(i\) outside the component, the projected line \(x_i^tF_j\) spans, as its support varies, the complete scalar polynomial space with its \(nd\) short zeros. This is the \(\delta=0\) pencil proof above, with \(x_i\) in the role of the projection. Its evaluations at the \(\lambda\) tall marks in this component consequently span all \(\lambda\) slots: \(C-nd=(d(N-n)+\lambda+1)/2\ge\lambda\) since \(N\ge3n,\lambda\le n\). These are the only entries of such a recipient needed in the following noncarrier tests.

For a pivot \(i\) **in** this component, project instead to
\[
 \big((x_i^tF_j(z_l))_{l\text{ tall in component},\, l\ne i},\
                        x_0^t F_j(z_i)\big).
\]
In the \(\delta=1\) pencil proof take the covectors \(f_0,f_1,g\) fixed while the parameter \(\tau\) varies. The vector \(F_j(z_i)\) always lies on the fixed line of \(g\), on which \(x_0\) is generically nonzero. Thus every required value \(x_k^tF_j(z_i)\) is a fixed multiple of the last slot. The displayed list spans all \(\lambda\) slots, as follows. Write \(D_0=C-nd\); in the pencil witness \(\widetilde u(t)=\sum_{\ell=0}^{D_0-2}(-\tau)^\ell t^\ell\). The other factor satisfies, by the same cyclic reduction,
\[
 v(t)\equiv (t^{D_0-1}+\tau t^{D_0})\,\widetilde u(t)
           \equiv t^{D_0-1}-(-\tau)^{D_0-1}
                \pmod {t^{2D_0-2}-1}.
\]
This is the actual degree-\(<D_0\) representative. Hence the projected entries at the other \(\lambda-1\) tall nodes have independent coefficient rows in powers \(1,\ldots,\tau^{D_0-2}\) by Vandermonde, and the last slot adds the nonzero degree-\((D_0-1)\) term, including the nonzero factor \(x_0^t g\) and the window product at \(t_i\). The witness may require \(x_0^tg\ne0\) even if label 0 belongs to the component; the affine slopes in that proof allow \(g(x_0)=1\). As in the previous proof all these spanning properties for fixed component data and chosen frames hold on common nonempty opens, and each recipient still has independent free first marks outside the component to realize its varying plane. The case \(d=1\) here also allows the three required covectors since \(a-d\ge3\).

For a full-rank witness in the reduced system one may now use the coordinate unit vectors in these slots, distinct for the recipients of the same noncarrier, including the fixed ratio rule for the last slot. Indeed consider only the noncarrier equations at tall marks described below. Their matrix has one scalar column per short line, and each noncarrier column depends linearly on the stated slots; all other variables and columns are unchanged. Multilinearity of a nonzero full-column minor then recovers actual line choices in place of the unit vectors. First consider only equations in the noncarrier recipient scalars: \(x_0^t L_l(z_l)=0\) for every marked moving pivot \(l\); and \(x_i^t L_i(z_l)=x_i^tL_l(z_l)\) for every noncarrier \(i\) and every marked moving pivot \(l\ne i\), together with \(x_i^t L_i(z_0)=0\) if the stationary owner is marked. These follow from the true extension, independently of any carrier variables, since the carrier is outside. In the unit-vector test, the first equations set all last slots to zero, hence each \(L_l(z_l)\) is zero by the fixed-line rule and the choice of at most one last-slot recipient for \(l\). The remaining equations now set every other slot to zero. Thus this **noncarrier-only** subsystem has full column rank, and multilinearity ensures the same for actual choices. No replacement of full polynomial data away from the tall nodes is necessary. After recovery use the *original* covector equalities: every noncarrier has \(L_i=0\), so \(G\) is supported on the two-plane annihilating all tall first marks except \(x_p\), and it vanishes at all \(\lambda\) tall third marks of the component.

## Carrier and simultaneous conclusion

The remaining equation \(x_p^tG=\sum_{j\ {\rm carrier}}x_p^tF_j\) is covered by the same linear Hall–Rado proof as before, now with \(K\le h+\lambda=C-B\), \(B=nd+1-\lambda\ge0\), and \(\delta=0\). Explicitly \(C\ge2nd\) and \(C-B-nd=(d(N-3n)+3\lambda-1)/2\ge1\), giving the same small-window and large-window inequalities. The carrier and noncarrier plane choices are on disjoint recipients, so the opens coexist for this component. Thus all forms vanish. The simultaneous derivative and integer interpolation arguments of the preceding theorem apply unchanged.

If \(2\mu-n=1\), take one thin component \(d=1,\ \lambda=\mu+1\), and \(\mu-1\) components \(d=2,\lambda=1\). The thin parity follows from \(\mu+nN\) odd and \(n\) odd, and \(\mu+1\le n\) since \(n\ge3\). The thick capacity holds at equality. The thin capacity then follows by adding the capacities: \(n(N-n)+(2n+1)(n+1)-(2N+1)\mu=2(rL-cE)\) by exact substitution: substituting \(r=n(N+1)+1,\ E=2N+1,\ 2c=r+n^2+\mu\) directly gives \(2(rL-cE)=nN+n^2+3n+1-(2N+1)\mu\), exactly the indicated expression. Thus the only remaining inequality holds by criticality.
