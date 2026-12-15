# Many ordinary channels: a subquadratic all-residue bound at \(d=b-1\)

**M.** Keep the strict H3 setting and notation of the two-block ordinary scalar construction. For \(\alpha=a-1\ge7\), write \(L=\alpha u+s\), \(0\le s<\alpha\). If
\[
                 u\ge6,\qquad u(u-4)\ge\alpha-1,
\]
then **every** \(c\) at \(d=b-1\) has full actual tangent rank. In particular \(u\ge\max(6,\lceil 2+\sqrt{\alpha+3}\rceil)\) suffices, placing the width threshold on the order of \(a^{3/2}\). This removes both the residue restriction and the stronger scalar-channel width. It does not cover all smaller widths or all \(d\).

## Using many ordinary rows at once

For \(1\le s<\alpha\), retain §§1–2 of the companion scalar-channel proof. They apply unchanged: \(b-4u-1=(\alpha-4)u+s-\alpha\ge0\), and the polynomial profiles exist since \(v\ge6\). Use \(g=\alpha-4=a-5\) ordinary rows and write \(f=u-4\). In the lower kernel choose the same injection \(S(x)\) and matrix \(A_u\) as there. Choose polynomials \(\rho_1,\ldots,\rho_f\) complementing \(D_u\) in \(U_u\). On the solution space \(S(x)\), freely prescribe all the ordinary scalar lifts
\[
              c_l(z)=\sum_{j=1}^f R(x)_{lj}\rho_j(z)
\]
using an arbitrary linear map \(R:\mathbb C^s\to\operatorname{Mat}_{g,f}\), independent of the common \(R\) coordinate of the actual graph (the letter here only denotes this display's coefficient map). These prescriptions are possible since every ordinary quotient component of \(A_uS(x)\) is zero, and the ordinary lifts on that subspace are unrestricted.

On the upper block the pure ordinary rows modulo its code form \(g\) copies of a space of dimension \(u\). Choose the cokernel of (2) of the companion proof to have dual the image of an arbitrary injective map \(B:\mathbb C^\chi\to\operatorname{Mat}_{g,u}\) supported on those ordinary quotient coordinates. Explicitly, the codimension-\(\chi\) subspace \(N'\subset N_{u+1}\) annihilated by these functionals contains the mixed target \(t_{u+1}\). Choose the vertical matrix \(A_{u+1}\) to be an isomorphism to a complement of \(\langle t_{u+1}\rangle\) in \(N'\). Then the upper block is injective and its cokernel has the required dimension. On each ordinary scalar axis identify the space of upper Gale row outputs with the ordinary quotient \(\mathbb C^{n_{u+1}}/U_{u+1}\) by the inverse of the isomorphism induced by \(\Gamma_{u+1}\). The lift-and-subtract argument of §3 applies simultaneously to all axes, so pure ordinary Gale outputs project to this exact cokernel as prescribed by the dual map \(B\).

Using upper row cross-coefficients on the lower labels, kill the four base polynomials in \(D_u\) and prescribe arbitrary values on each \(\rho_j\) independently in every upper row. Applying the fixed quotient isomorphism above makes the resulting coefficient matrix range over all \(X\in\operatorname{Mat}_{f,u}\). Thus for a fixed lower kernel vector \(x\) and upper cokernel dual vector \(y\), the pairing of the transferred output is, up to a common sign,
\[
          \langle R(x)X,B(y)\rangle
          =\sum_{j,t}X_{jt}\bigl(R(x)^tB(y)\bigr)_{jt}.
\]
No entries of the common paired marks have been varied separately per edge in this calculation: this is the image of actual cross-coefficients of a single Gale array for the two fixed blocks.

## No simultaneous zero of the products

For fixed projective nonzero \([x],[y]\), \(R(x)\) and \(B(y)\) are independently arbitrary matrices. Stratify the locus \(R(x)^tB(y)=0\) by \(k=\operatorname{rank}R(x)\). Its codimension is
\[
               (g-k)(f-k)+ku .
\]
Indeed a rank-\(k\) matrix has dimension \(k(g+f-k)\) by choosing its column space and a surjection onto it. Its transpose then imposes \(k\) independent conditions on each of the \(u\) columns of \(B(y)\). At \(k=0\), the cost is \(gf\ge2(\alpha-4)\ge\alpha-1\). If \(k=f\), the cost is \(fu\ge\alpha-1\). At every remaining \(k\ge1,\ k<f\), the cost is at least \(g-k+ku\ge g+u-1\ge\alpha-1\). This covers all possible ranks \(k\le\min(f,g)\).

The projective parameter space of the two vectors has dimension \(s-1+\chi-1=\alpha-2\), strictly smaller than every cost. The incidence therefore misses a nonempty open of the coefficient maps \((R,B)\). On that open \(R(x)^tB(y)\ne0\) for all nonzero pairs (and in particular \(B\) is injective). Consequently for **each fixed nonzero** lower kernel vector \(x\), variation of the cross-coefficients sends \(x\) onto the entire upper cokernel. This is a transitivity result, not the much stronger claim that all linear maps between these spaces are attained.

This condition is open on the exact-rank charts of the actual graph family and the eventual pair configurations: failure is the projection of a closed incidence in the product of the projectivized kernel and cokernel dual bundles, hence is closed. The witnesses above therefore intersect the invertible-completion and simple-spectrum opens exactly as in §4 of the companion proof. As there, for any finite set of prescribed lower-upper pairs, these open properties hold simultaneously at common actual marks, by irreducibility.

## Global incidence

Use \(T-J\) lower and \(J\) upper blocks when \(J<T\). Fix actual marks and diagonal Gale blocks satisfying the simultaneous transitivity and rank properties. For any nonzero tuple of lower kernel vectors, at least one component is nonzero. Varying the cross-coefficients from just that component onto each upper block can independently attain every upper cokernel vector, and the coefficients for different upper blocks are disjoint. Therefore requiring that tuple to vanish in the sum of upper cokernels costs exactly \(J\chi\) independent linear equations on the cross-coefficients. There are only \(s(T-J)-1\) dimensions of projective tuples and \(s(T-J)\le J\chi\) by \(\sigma\ge0\). Thus generic actual cross-coefficients kill no nonzero lower kernel tuple. The whole Gale map is injective by the upper diagonal injections. If \(J\ge T\) use only upper and plain blocks as in §5 of the companion proof.

For \(s=0\) the lower block already has balanced dimension, so choose its vertical matrix isomorphically onto a complement of the mixed target \(t_u\) in \(N_u\), with any ordinary lifts. This kills the entire kernel by (2); since \(J=c-uT\ge0\), \(T\) such blocks and \(J\) plain blocks suffice. All coordinate and open-set requirements remain valid, since only one block at a time is needed to witness its open and \(b\ge 4u+1\) for \(\alpha\ge7,u\ge6\).

The same actual tangent and integer-grid conclusion follows in each case.

**Exact smaller-axis variant.** The same proof also applies to any a≥6 with u≥4, b≥4u+1, and
~~~~text
(a-5)(u-4) >= a-2,  u(u-4) >= a-2,  (a-5)+u-1 >= a-2.
~~~~
These are precisely the three sufficient estimates used above for k=0, k=f, and intermediate k. They allow the two joint coordinate blocks and ensure the auxiliary ordinary coefficient spaces have the required dimensions. For a=7 they hold at u≥7, so all residues there are covered already at u=7 (whether or not the one-channel bound applies).
