# Wide high-normal strips for arbitrary growing normal ratios

**M.** Let \(a\ge5,\ b\ge100a^4\), and \(4\le a\le b<c<(a-1)(b-1)\). Put \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r\) and \(d=E-L\). Suppose
\[
 d=k(b-1)-\eta,\qquad k\ge1,\qquad a\ge2k+3,\qquad 1-k\le\eta\le a-2k-3.
 \tag{1}
\]
Then the actual \(r\)-point tangent sum is full, and the integer-grid bridge applies. This covers unbounded \(k\) and actual high normal dimensions, with all corresponding \(c\); there is no extra parity, Gale rank, or ratio condition. The \(k=1\) case also has a separate smaller \(100a^3\) bound proved in the preceding packet. This is a theorem on the stated strips, not unrestricted H3.

## Critical arithmetic and integer block allocation

Use \(G=a-k-3,\ q=k+\eta\le G,\ \alpha=kG+q+k(k+1)=k(a-1)+\eta\), and \(X=a-k-1\). Then
\[
 E=(k+1)b+C,\quad r=Xb-C,\quad C=a-k-2-\eta\ge k+1,\quad
 (k+1)L-E=\alpha .
\]
Write \(e_{\rm tot}=(k+1)c-r\). From the critical interval,
\[
 e_{\rm tot}+1>\frac{(r-1)(\alpha-1)}{E+1}> k,\qquad
                (k+1)e_{\rm tot}<\alpha X .
\]
For the lower bound use \(r-1\ge(X-1)b\), \(E+1\le(k+2)b\), \(X-1\ge k+1\), and \(\alpha\ge k(2k+1)+1\). The upper bound follows from \(c\le rL/E\) and \(r/E<X/(k+1)\).

Take \(J=2a\) blocks. Set \(p=\lfloor(\alpha-1)/(k+1)\rfloor\ge2k-1\). Choose each \(e_i\) either zero or between \(k\) and \(p\), with \(\sum e_i=e_{\rm tot}\). This is possible: \(Jp\ge a\alpha/(k+1)>e_{\rm tot}\) because \(p\ge\alpha/[2(k+1)]\). With \(j=\lceil e_{\rm tot}/p\rceil\), we have \(e_{\rm tot}\ge jk\): this is immediate for \(j=1\), while for \(j\ge2\), \(e_{\rm tot}>(j-1)p\ge jk-1\). Allocate the remainder freely across \(j\) such parts.

Choose each \(n_i\equiv-e_i\bmod(k+1)\) between the lower endpoint \((k+1)b e_i/\alpha+5a+2\) and upper endpoint \(b-1\). Round to the residue class. The count \(e_i\le p\) gives a gap at least \(b/\alpha\) before the lower additive constant, so all intervals are nonempty. The sum of rounded lower endpoints is at most \(Xb-b/\alpha+12a^2\le r\), using the integer strict gap above and \(\alpha<a^2,\ b\ge100a^4\). Upper endpoints sum to at least \(2a(b-k-1)\ge r\). Congruences agree because \(\sum e_i=(k+1)c-r\), so choose \(n_i\) summing to \(r\). Put \(u_i=(n_i+e_i)/(k+1)\) and \(h_i=n_i-u_i\), summing respectively to \(c,r-c\).

In each block write \(n,u,h,e\) with \(n=(k+1)u-e\). If \(e>0\), we have \(k\le e<u\), and \(n<b\). Pack \(b-n\) items of length \(e\) and \(n\) of length \(e-k\) into \(G\) bins: one anchoring mixed bin has capacity \(n-e-k\), \(q-1\) other mixed bins of capacity \(n-k\), and \(G-q\) ordinary bins of capacity \(h\). Sequential greedy loses at most \(e-1\) slots per closed bin. The sufficient inequality is
\[
 (k+1)be\le
    \alpha n-\{(G-q)+(k+1)(G+1)\}e-(k+1)qk+(k+1)G .          \tag{2}
\]
It holds by the lower bound on \(n\): the two nonconstant costs divided by \(\alpha\) are at most \(2a+1\) and \(2a\), respectively, using \(e\le\alpha/(k+1)\), \(q\le a\), \(\alpha\ge k(a-1)\). If \(e=0\) no normal bands remain. Bounds also ensure each bin can accommodate its assigned items and \(u>k\) when \(e>0\).

## Actual mixed graph model

Use \(b\) coordinate \(y_j\) as second marks; the distinguished first marks have first coordinate zero and the next \(k+1\) coordinates \(v_l(t_j)=t_j^{lu}\), followed by coordinate one in row \(k+2\). Let \(\beta(y_j)=1\). Partition the \(y_j\)'s into \(k+1\) groups, the first \(k\) each owning \(u\) selected labels, the last owning \(u-e\) plus at least one unselected label. Let \(F\) be the span of their indicators; add \(b-k-1\) annihilator pairs in row \(e_0\) to require \(R=H_0\in F\). Write \(Q_l=H_l\) for \(1\le l\le k+1\). In each of the \(G-q\) ordinary extra rows use the \(b-1\) eigenpairs \(e_j+\theta e_{k+1}\), giving \(H_j=-Q_{k+1}M_j+c_j\beta\). In each of the \(q\) mixed extra rows use eigenpairs \(e_j+e_0+\theta e_{k+1}\) and one mixed pair \((e_j+e_{k+1},Y_j)\) with \(Y_j=(I-M_j)^{-1}g_0,\ \beta(g_0)=1\). The actual common radial equation there is \(H_j=-R-Q_{k+1}M_j+c_j\beta\) with \(c_j=R(Y_j)-Q_{k+1}(g_0)\).

This gives \(b+(b-k-1)+G(b-1)+q=r\) actual pairs and common annihilator dimension \(E=(k+1)b+(k+1)+(G-q)\): independent coordinates \(R,Q_1,\ldots,Q_{k+1}\), and the \(G-q\) ordinary \(c_j\)'s. Row \(k+2\) is determined by the \(b\) distinguished radial equations. For a selected actual normal in a mixed row, using \(R(y_i)=0\), the real pointwise equation is
\[
                 Q_{k+1}(g_0+M_j y_i)=R(Y_j).
 \tag{3}
\]
In an ordinary row the graph value on label \(i\) must belong to the right evaluation code as before.

## Normalized Fourier cuts, including the higher-order own constraints

Use right Gale code consisting of evaluations of degree-\(<u\) polynomials at the \(n\) selected distinct nodes. Start with generic nodes so selected \(u\)-th powers are distinct and outside \(u\)-th powers avoid them. The polynomial \(R\) for each indicator group vanishes at its owned nodes, so all first \(k\) groups have \(R=0\). The last group has \(R_B=p_B T\), where \(p_B\) is the product of its \(u-e\) owned roots and \(\deg T<e\).

As the distinguished first coordinate is zero, the \(Q\)-equations are homogeneous and independent of \(R\). Put \(p_n(z)=\prod_{\rm selected}(z-t_i)\). At each column \(j\) with \(Q_{lj}(z)\) of degree \(<u\),
\[
 \sum_l(z^{lu}-t_j^{lu})Q_{lj}(z)
               = (z^u-t_j^u)p_n(z) S_j(z),\qquad \deg S_j<e .
\]
This follows from the two factors and, at owned columns, the simultaneous own vanishings provide the necessary double root. Division by \(z^u-t_j^u\) identifies the degree-block polynomials with the \(Q\)-lists by an invertible triangular relation; \(Q_{k+1,j}\) is the top \(u\)-block of \(p_n S_j\). In particular if \(e=0\) then also \(R_B=0\) and the block is done.

It remains to normalize the owned-column constraints in a way valid in the cyclic limit. Write the \(u\)-blocks of \(p_n S_j\) as \(B_0,\ldots,B_k\). At owned \(t=t_j\), all \(Q_{lj}(t)=0\) iff all \(B_l(t)=0\), by the triangular relation. The latter are equivalent to the \(k\) partial sums \(C_r=\sum_{\ell=0}^{r-1}t^{u\ell}B_\ell(t)=0\), \(1\le r\le k\), since the full sum equals \(p_n(t)S_j(t)=0\). Set
\[
                   p_n(z)=z^n-1+\epsilon p_1(z)
\]
with generic \(p_1\) of degree \(<n\), and continue the simple roots analytically from their root-of-unity limits \(\zeta_i\). The equations are equivalently \(C_1=0\) and \((C_r-C_{r-1})/\epsilon=0\), \(2\le r\le k\), for \(\epsilon\ne0\). All are regular at zero because every middle block of \((z^n-1)S_j\) is zero. At the limit the first equation is \(-S_j(\zeta_j)=0\); the others evaluate precisely the corresponding middle blocks of \(p_1 S_j\).

For each owned label these limiting equations are independent on the lowest \(k\) coefficients of \(S_j\), for a generic common \(p_1\). To see a nonzero polynomial witness, for this one label use coefficient variables \(\lambda_j\) of monomials \(z^{ju-j}\) in \(p_1\), \(1\le j\le k-1\). On \(S\) of degree \(<k\), such term contributes only to blocks \(j-1,j\), and in block \(j\) its coefficient functional is proportional to the weighted tail \(\sum_{\ell\ge j} S_\ell\zeta^{\ell}\). In the determinant of the \(k\) tests the coefficient of \(\prod\lambda_j\) is precisely the product-form determinant of the total evaluation and these \(k-1\) tails: \(\lambda_1\) can be used only in row block 1 (block zero is not one of the derivative rows), then \(\lambda_2\) must be in block 2, and so on. These tests are independent, by successive tail differences at a nonzero \(\zeta\). A finite intersection makes all owned tests hold together. Generically the selected \(u\)-th powers split apart when \(\epsilon\ne0\), since the values of \(p_1\) at the \(n\) distinct roots can be independently prescribed and determine their first-order displacements.

Thus solve the lowest \(k\) coefficients at each owned column in terms of the top \(e-k\) coefficients, continuously near the limit. This proves a rigorously normalized owned-band size \(e-k\), not the size of the unnormalized kernel at roots with colliding \(u\)-th powers. At the limit \(Q_{k+1,j}=z^{u-e}S_j\), for all columns, since in \(p_n S_j=(z^n-1)S_j\) only the highest block contributes there.

## Test the normalized variables with actual graph rows

In the first mixed row use exponent slots \(e+k,\ldots,n-1\); in other mixed rows use \(k,\ldots,n-1\); in ordinary rows use \(u,\ldots,n-1\). Assign the already packed bands in consecutive slots in each row. Multiplying by a power of \(t_i\), put every outside column's entire interval in its slots. For owned columns put its highest \(e-k\) coefficients in its slots, with the lowest \(k\) coefficients spilling only to the preceding exponents. Zero-length bands are omitted because the normalized polynomial is already zero. Negative exponents of \(t_i\) are allowed as scalar choices; the resulting Fourier products at the roots have exponents within \(0,\ldots,n-1\), by construction.

In the anchoring mixed row the first \(e\) slots therefore report exactly the first \(e\) coefficients of \(R(Y)=\beta_B(Y)R_B\) by (3). They force \(R_B=0\) when \(\beta_B(Y)\ne0\). The other mixed equations now have zero right-hand side. In each row solve the bands from right to left: later bands are the only ones that can spill into a given band's slots. The top prescribed coefficients force the entire polynomial at each owned column by the normalized minor, and all coefficients were tested at outside columns. Hence the full normalized kernel is zero. This is an actual rank test in continuously parameterized variables; its nonzero minor persists for generic distinct nearby \(u\)-th powers, even if their powers collide at the Fourier limit.

To realize the graph data at the anchor, prescribe \(V_i=g_0+M y_i\) giving the selected coefficient shifts, adjusting its own coordinate to ensure \(\beta(V_i)=1\); the own constraint makes this invisible. The rank witness with formal \(\beta_B(Y)=1\) is an open condition on these vectors. Intersect with the nonempty open that the \(n<b\) vectors \(y_i-V_i\) be independent in \(\ker\beta\). Then set \((I-M)y_j=g_0\) at one outside \(y_j\) in group B and complete invertibly preserving \(\beta\). This is possible because the selected columns of \(I-M\) are \(g_0+(y_i-V_i)\), independent with \(g_0\). This gives \(\beta_B(Y)=1\) literally. In the nonanchor mixed rows the right side of (3) is irrelevant once R vanishes and the same graph choices extend to invertible maps. The ordinary graph rows are freely realized by \(M_j y_i\), with the own-coordinate adjustment enforcing \(\beta=0\). All these rank conditions are nonempty opens in the actual graph parameter family, and intersect the simple-spectrum opens needed to make the eigenbasis pairs literal. Thus the block minor is witnessed on actual pairs near the normalized specialization, not inferred from a dimension budget.

Use the finitely many blocks on disjoint Gale rows/labels; their rank opens on actual pairs coexist generically. Full Gale injectivity yields full original tangent rank. This proves (1), not arbitrary \(d\), and no Lean or official acceptance is inferred. A genuinely remaining issue is to bridge the residue gaps between these high-normal strips and to cover all moderate aspect sizes without extra hypotheses.
