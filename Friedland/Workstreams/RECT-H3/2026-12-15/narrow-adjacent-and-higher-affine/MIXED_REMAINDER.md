# Removing the mixed-slot rounding loss for the adjacent layer

**M.** In strict H3, \(n=a-2\ge3,\ N=b-1\ge3n,\ E=2b-1\) suffice for full actual tangent rank for **every** admissible \(c\). This note uses the preceding private-broadcast and multiple-broadcast proofs, including their common true first derivative and disjoint evaluation components. The proof below concerns the remaining case \(t=2\mu-n\ge2\), where \(\mu=2c-r-n^2\). If \(\mu=0\) use the simple adjacent proof; if \(1\le\mu\le n/2\) use the private-broadcast proof; \(t=1\) is in the multiple-broadcast proof.

## The one large component

By criticality \(t\le(2n^2+5n+2)/(2N+1)\). Since \(N\ge3n\), this is strictly less than \((n+3)/3\). Thus \(n\ge3t-2\); write \(n=3t-2+2q\) (same parity), \(q\ge0\). Split into \(\mu-t\) ordinary components with \(d=2,\ s=1,\ \lambda=1\), and one component with
\[
 d=s=t,\qquad \lambda=\mu+1=2t+q .
\]
The totals are \(n,\mu,n+1\), respectively. The ordinary components satisfy the multiple-broadcast proof with equality in (2); the large component has \(m=tN+\lambda\) labels and
\(C=(m+nt+t)/2\) third coordinates, integral since the other components have integral dimensions and the total is \(c\). It contains the stationary tall mark \(0\), and its \(M_0=\lambda-1=\mu\) other tall marks are moving pivots. There is an outside carrier pivot \(p\) since \(n-M_0=t-1+q\ge1\). Write \(h=m-C\). Subtracting the ordinary components' capacities from the aggregate equality gives
\[
                     h+n\lambda-Nt=\sigma\ge0 .
\]
In this one component each short recipient loses its \(nt\) forced roots and has a residual \(t\)-space of forms \(F_j\) by the same two-coordinate radial rank count. The tall extension must obey \(x_0^tG=0,\ Gz_0=0,\ x_i^tG=x_i^t L_i,\ Gz_l=L_lz_l\) at the moving labels \(l\) in the component, and \(x_i^tG=x_i^tL_i\) as covectors for every moving pivot including those outside. Here \(L_i=\sum_j\gamma_{ij}F_j\). As before, different components may use different witnesses for the move coefficients; the open rank conditions must and do coexist on their common parameter space.

## Exterior span for a single recipient

Fix the first marks in this component, the tall first marks, and nodes, generally. The \(n-t\) first marks of each recipient outside the component still allow its support to vary independently among two-planes in the annihilator of its \(t\) own marks inside. Write \(D=C-nt\) and divide the form by its forced window product. For any unmarked moving pivot \(i\), the projected \(t\)-space of polynomials \(x_i^tF_j\) has Plücker vectors spanning the **whole** \(t\)-th exterior power of the scalar polynomial space with the window zeros. For a marked pivot \(i\), project instead to the scalar polynomial divided also by \(z-z_i\), together with the extra coordinate \(x_0^t F_j(z_i)\), where \(z_i\) denotes the node in polynomial expressions. Again the Plücker vectors span the entire \(t\)-th exterior power (in dimension \(D\)). Moreover one may keep the direction of \(F_j(z_i)\) fixed while varying its plane in this latter test: hence all other cross evaluations at that node are fixed multiples of the extra coordinate.

Here is a proof of both assertions. With \(e=0\) for the unmarked case, \(e=1\) for marked, use independent covectors \(f_0,\ldots,f_t,g\) annihilating the \(t\) own first marks with evaluations \(1,0,\ldots,0,0\) on \(x_i\). There is room since \(n\ge2t\); in the marked case take \(g(x_0)\ne0\). Use planes spanned by \(f=f_0+\sum_{\ell=1}^t a_\ell f_\ell\) and \(g\), and write the divided form \(fu+gv\), with \(u=(z-z_i)^e\widetilde u\). At the \(2D-t-e\) nonroot, non-pivot nodes take roots of \(z^{2D-t-e}=1\), avoiding \(z_i\) if marked. Prescribe the external radial slopes by the free first marks so that
\[
 v(z_l)= z_l^{D-t}\prod_{j=1}^t(1-\xi_j z_l)\widetilde u(z_l).
\]
Indeed the coefficients of the product below the constant term are the independent parameters \(a_1,\ldots,a_t\) in the sense that we set \(1+\sum a_\ell z^\ell=\prod(1-\xi_j z)\); the required slope in \(v/u\) is divided by \((z_l-z_i)^e\). The freely prescribed evaluations of the \(t+2\) covectors suffice, including setting \(g(x_l)=1\). The polynomial \(v\) must have degree \(<D\). On reducing modulo \(z^{2D-t-e}-1\), its forbidden coefficients are precisely the recurrence
\[
 \widetilde u_{k+t}+a_1\widetilde u_{k+t-1}+\cdots+a_t\widetilde u_k=0,\quad
            0\le k<D-t-e.
\]
No wrapped term reaches those degrees, since \(D>t\). For distinct \(\xi_j\) this gives a basis of moment vectors \((1,\xi_j,\ldots,\xi_j^{D-e-1})\). Their \(t\)-fold wedges span the desired exterior power when \(e=0\), by multilinearity and Vandermonde interpolation.

For \(e=1\) the extra coordinate on column \(j\), up to a common fixed nonzero factor, is
\[
                 (z_i^{D-t}-\xi_j^{D-1})\prod_{k\ne j}(1-\xi_k z_i).
\]
This follows by multiplying the geometric series and reducing the final term of exponent \(2D-t-1\). The ordinary minors without this coordinate are the alternants of the monomial basis of \(U=\mathbb C[X]_{<D-1}\). A minor with it is the alternant of \(t-1\) rows from the basis of \(W=(1-z_i X)U\) and the row \(B=z_i^{D-t}-X^{D-1}\), by expanding along the extra row. We have \(B\notin U\), \(B\notin W\) since \(z_i^{2D-t-1}\ne1\) and \(z_i\ne0\). Hence
\[
 \textstyle\bigwedge^t\mathbb C[X]_{<D}
 =\bigwedge^t U\ \oplus\ \big(B\wedge\bigwedge^{t-1} W\big).
\]
Indeed projection along \(B\) identifies \(W\) with \(U\). The alternant map on exterior powers of polynomials is injective by its distinct monomial expansion. Thus the minor polynomials are linearly independent, as claimed. At the marked point only the fixed \(g\) direction occurs. All assertions are open via finitely many witnesses; separate witnesses for each recipient and pivot therefore work for generic fixed data, including frames as needed, just as in the one-dimensional pencil proof.

In particular for a recipient assigned to a single noncarrier \(i\), its columns can be replaced in a rank-minor test by any \(t\)-plane in the \(\lambda\) evaluation slots at the tall nodes: use \(x_i^tF_j\) except at \(i\) itself, where the extra coordinate is used. Evaluation is surjective since \(D\ge\lambda\); all cross entries there are fixed multiples as stated. This replacement means only that any nonzero maximal minor, multilinear in the corresponding exterior column blocks, is nonzero for some actual choices. Likewise, when \(k<t\) specified tall roots are imposed on a recipient, for any unmarked pivot its remaining projected planes span the full exterior power of order \(t-k\) on the remaining scalar space. This follows by contracting by the \(k\) independent evaluations; these impose genuine vector zeros by the radial test and independence with the projection mark. The contraction maps onto the exterior power of the common kernel. The same property holds for the evaluations of these planes in the remaining tall slots.

## Tall rows and allocation

For each marked moving pivot \(l\), the noncarrier-only necessary rows are \(x_0^tL_l(z_l)=0\), and \(x_i^t(L_i-L_l)(z_l)=0\) for every noncarrier \(i\ne l\). At 0 they are \(x_i^tL_i(z_0)=0\). Think of one row per noncarrier \(i\) per tall node, using its own special row if marked. None uses the carrier, since the carrier is unmarked. Only these rows will be used to bound the noncarrier ambiguity; later we restore the full covector equations for \(G\).

Put \(\lambda=ft+r_0,\ 0\le r_0<t\). Allocate \(f\) raw recipients to each of the \(n-1\) noncarriers, each such recipient appearing only at that pivot, and set
\[
 M=\lfloor(n-1)r_0/t\rfloor,\qquad w=(n-1)r_0-Mt .
\]
Use \(M\) full mixed recipients and if \(w>0\) a last mixed recipient whose first \(w\) dimensions are needed here. All remaining actual recipients go to the carrier. If \(w>0\), also include the last mixed recipient at the carrier with a further free scalar coefficient when it exists. If the indicated noncarrier roster exceeds \(N\), pad only at its **end** by formal dummy column blocks and delete them after proving independence. Dummies require no actual labels: raw blocks may just have their indicated coordinate slots, and mixed blocks may use arbitrary scalar \(t\)-planes in \(\lambda\)-space with generic vector directions in \(x_l^\perp\) at each tall node \(l\). This has the evaluation and contraction properties above; no carrier use is needed when the last block is dummy. Deleting all dummy columns then proves the required statement for the original noncarrier rows. In the case \(w>0\) impose \(t-w\) auxiliary tall zeros on that last mixed block solely to test injectivity on this restricted space; these are not assumed in the actual kernel.

When \(r_0=0\), raw slots alone suffice: choose full coordinate blocks. At each marked pivot the special row kills its own coordinate, hence \(L_l(z_l)=0\) by the fixed direction for the unique raw slot there. All remaining coordinate rows now give zero. Otherwise at every marked pivot retain \(r_0\) rows including the own row, and give its raw blocks the complementary coordinates. Their own coordinate then vanishes, so they have no outgoing cross entries at the marked node. For unmarked pivots we may leave an arbitrary \(r_0\)-dimensional linear row test on their slots after the marked nodes are settled, since their raw wedges span all choices of complementary columns. The choice of marked residual rows is specified next.

## Settling the marked pivots

There are \(m_0=\lambda-1\) marked moving pivots. We assign their residual rows to the \(M\) full mixed recipients only. Write \(p_0=\lfloor t/r_0\rfloor\). If \(m_0\le p_0 M\), assign each marked pivot a single mixed recipient, with at most \(p_0\) pivots assigned to one. Its \(r_0\) retained rows include the own row; choose their \(r_0\) roots disjoint among pivots serving the same recipient, possible since \(p_0r_0\le t\le\lambda\) and each has a distinct mandatory own root. The own row kills its mixed recipient's value at that node by the radial and stationary evaluations. All marked \(L_l(z_l)\) now vanish. The retained rows therefore force \(r_0\) distinct vector zeros per pivot on its recipient.

For clarity, failure of this allocation can occur only for \(p_0=1\). Indeed write \(q=kt+r_0\); then \(m_0=(2+k)t-1+r_0\), \(M=(3+2k)r_0+\lfloor(2r_0-3)r_0/t\rfloor\). If \(r_0=1\) the assertion follows by substitution. Otherwise write \(t=p_0 r_0+v,\ 0\le v<r_0\). Then
\[
 p_0M-m_0\ge ((1+k)p_0-3-k)r_0+3+k
             +p_0\lfloor(2r_0-3)r_0/t\rfloor .
\]
For \(p_0\ge3\) or \(p_0=2,k\ge1\) this suffices. For \(p_0=2,k=0\) use \(t<3r_0\) and \(3-r_0+2\lfloor(2r_0-3)/3\rfloor\ge0\).

In the remaining case \(p_0=1,\ m_0>M\), one has \(3r_0\le2t\) and \(2m_0\le3M\). For the first, \(3r_0>2t\) would give \(r_0\ge3,\ n\ge3t+4\), whence \((n-1)r_0/t>2(n-1)/3\ge(n+t)/2=m_0\). For the second, \(M\ge\lfloor(n-1)/2\rfloor\) and \(n\ge4t-1\) imply the result for \(t\ge4\); at \(t=3,r_0=2\) it follows directly from the formula for \(M\) (and \(t=2\) is impossible).

Use \(m_0-M\) disjoint triples of marked pivots, each assigned two different full mixed recipients, with the other pivots assigned one-to-one to the remaining full mixed recipients. In one triple \(i,j,l\), assign \(A,B,A+B\), respectively, with unit weights. At \(i\) retain its own and the \(l\)-row, and \(r_0-2\) fresh roots; at \(j\) retain its own and \(r_0-1\) other fresh roots disjoint from the former and from \(l\). This is possible since \(\lambda\ge2t\). At \(l\) retain the own row. The own rows at \(i,j\) kill the respective values of \(A,B\) there. The \(i\)-to-\(l\) row gives \(x_i^tB(z_l)=0\), so \(B(z_l)=0\); the own row at \(l\) now kills \(A(z_l)\). Thus for all triples and singletons the marked \(L_l(z_l)\) vanish. Counting the other retained primary rows gives \(r_0\) distinct zeros of \(A\) and \(r_0+1\) of \(B\), with only \(l\) in common. Choose positive \(u,v\le t-r_0\) summing to \(r_0\), possible by \(3r_0\le2t\). Use the remaining \(r_0-1\) rows at \(l\) at \(u\) roots of \(B\) alone and \(v-1\) roots of \(A\) alone; they force the opposite value zero. The counts become \(r_0+u,r_0+v\), at most \(t\) each. Distinctness here is required only within this triple. This completes the marked assignment. In using the displayed comparisons the projections against distinct tall first marks are nonzero on the relevant radial lines, an ordinary open which can be imposed together with all contractions.

## Unmarked pivots and the carrier

After the marked tests the full mixed blocks have lost \(m_0r_0\) independent tall evaluations in total. With the auxiliary restriction on the last block, the remaining dimension is exactly \(U r_0\), where \(U=n-1-m_0\) counts unmarked noncarriers. Each block has remaining size at most \(t\). At an unmarked noncarrier the \(\lambda\) candidate rows on these variables are evaluations of the weighted sum under its first mark, since the marked \(L_l(z_l)\) already vanish.

Any \(k\) of the \(U\) unmarked row spaces have summed rank at least \(kr_0\) for generic weights and planes. To see a witness for one such test, collect whole remaining blocks into at most \(k\) bins until their cumulative size is at least \(kr_0\); close a bin as soon as it reaches \(r_0\). This requires at most \(k\) bins and each has size at most \(t+r_0-1\). Assign each bin only to its own pivot in this test. By the contraction property each of its block images spans the full corresponding exterior power in the coordinate slots after its prescribed zeros. There are at least \(\lambda-t\ge t+r_0\) free coordinates for every block, so disjoint representatives within a bin exist by greedy choice, and multilinearity gives independence for actual planes. This is a separate rank-open test for each set of pivots, on the same mixed-support and weight space. The linear Hall–Rado theorem with \(r_0\) copies of each row space now gives \(r_0\) linear row tests at each pivot, jointly independent. Select the complementary raw-column spaces as described before. This proves injectivity of the noncarrier-only tests on the restricted mixed roster and raw variables. Every raw substitution may be undone by the proved exterior spanning: the determinant uses each full \(t\)-column block via its exterior product. All mixed variables used here were genuine vector-valued evaluations, not independent scalar surrogates. In particular once the raw substitutions are undone, the same nonzero rank minor survives, even though individual marked-slot eliminations need not remain literally triangular.

Drop the auxiliary \(t-w\) zeros when \(w>0\). The remaining ambiguity injects into the last mixed block, with dimension at most \(t-w\), since all other blocks were injective and the indicated restriction had zero kernel. If its last block was dummy, deleting the padded columns leaves no ambiguity. For \(r_0=0\) or \(w=0\) there is no ambiguity either.

For fixed noncarrier variables satisfying the original extension equations, the freedom in \(G\), if any, consists of a form supported on the two-plane annihilating every tall mark except the carrier first mark, killing all \(\lambda\) tall third marks in this component. Its carrier projection is injective and has image of dimension \(B=nt+t-\lambda\) by the earlier radial count (here \(t\ge2,\lambda=\mu+1\le n+1\)). Denote that image by \(B_*\). Modulo \(B_*\), the projection of the whole last mixed block at the carrier can be required injective, independently of the previous rank conditions. Indeed the projection has full exterior span in the scalar window space of dimension \(C-nt\), and
\[
                     C-B-nt=(t(N-3n)+3\lambda-t)/2\ge 2t.
\]
All conditions imposing injectivity or projection ranks are nonempty open in the same support parameters; the tall image is independent of the outside short first marks. Restrict the possible noncarrier ambiguities to those admitting an extension without the carrier equation and choose a linear lift \(G\) there. The carrier coefficient of the last mixed block is a new free scalar. In the carrier equation modulo \(B_*\) its highest-degree contribution is the injective projection of that ambiguity, while the chosen lift is fixed.

Finally the remaining complete carrier blocks have total dimension plus that ambiguity at most \(h+\lambda=C-B\), by \(Nt\le h+n\lambda\) and the roster count. They may be chosen independent after also projecting out the leading ambiguity image of dimension \(<t\). Indeed each has exterior span of order \(t\) in its window space. For \(k\) carrier windows the joint dimension is at least
\[
          C-B-(t-1)-t\max(0,n-k+1)
\]
by the same window-intersection proof, using \(C\ge2nt\). For \(k\le n\) this is at least \(kt\) by the preceding inequality; for \(k>n\) use the actual ambiguity dimension rather than \(t-1\) and the aggregate count. Hall–Rado with \(t\) copies per window followed by exterior multilinearity proves the assertion. A leading minor in the free carrier coefficient then kills all ambiguity and carrier variables, and the remaining homogeneous tall projection is injective. This completes the true derivative rank proof and integer bridge. No unrestricted H3 conclusion outside the displayed layer is implied.
