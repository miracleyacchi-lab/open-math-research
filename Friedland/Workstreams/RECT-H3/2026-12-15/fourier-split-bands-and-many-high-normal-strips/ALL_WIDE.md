# All third dimensions at normal dimension \(b-1\) for wide first axes

**M.** Let \(a\ge5\), \(b\ge100a^3\). For **every** strict rectangular H3 integer \(c\) with \(d=E-L=b-1\), the actual critical tangent span has full rank and the usual integer-grid bridge applies. Neither a parity restriction on \(a,b\) nor a selection of one \(c\) is needed. This strengthens the earlier Fourier-family proof at the price of one mixed graph row and a normalized (rather than actual-at-the-limit) Fourier specialization.

## Actual critical arithmetic and local budgets

Here \(E=2b+a-3\), \(r=(a-2)b-a+3\), \(L=b+a-2\). Put \(e_{\rm tot}=2c-r\). The critical inequalities \( (r-1)L/(E+1)<c\le rL/E\) imply
\[
 0\le e_{\rm tot}\le (a-2)(a-1)/2-1 .
\]
Indeed \(e_{\rm tot}+1>(r-1)(a-2)/(E+1)>0\), and \(e_{\rm tot}\le r(a-1)/E<(a-2)(a-1)/2\).

Take \(J=a+1\), \(p=\lfloor(a-2)/2\rfloor\). Choose integers \(e_i\in[0,p]\) summing to \(e_{\rm tot}\), possible since \(Jp\ge (a-2)(a-1)/2-1\). For \(n_i\) allow any size of parity \(e_i\) between the lower endpoint \(2be_i/(a-1)+3e_i+2\) and upper endpoint \(b-1\). Round the lower endpoint up and upper endpoint down to allowed parity. Each interval is nonempty since \(2e_i\le a-2\) and \(b/(a-1)>3p+5\). The sum of rounded lower endpoints is at most
\[
 (a-2)b-\frac{2b}{a-1}+3e_{\rm tot}+4J \ \le\ r ;
\]
the last inequality follows directly from \(b\ge100a^3\) and \(e_{\rm tot}<(a-2)(a-1)/2\). The sum of the upper endpoints is at least \(J(b-2)\ge r\). Since \(\sum e_i\equiv r\bmod2\), we can choose \(n_i\) in these intervals summing to \(r\). Put \(u_i=(n_i+e_i)/2\), \(h_i=n_i-u_i\); then \(\sum u_i=c,\ \sum h_i=r-c\).

For one block write \(n,u,h,e\) with \(n=2u-e\). The lower and upper endpoints ensure \(e<u<n<b\). For \(e>0\) pack \(b-n\) bands of length \(e\) and \(n\) bands of length \(e-1\). There are \(G=a-4\) bins: one mixed bin of capacity \(n-e-1\), and \(G-1\) ordinary bins of capacity \(h\). A sufficient greedy bound for these possibly unequal bins is that total item length is at most total capacity less \(G(e-1)\): every closed bin wastes at most \(e-1\). This is
\[
       2be\le(a-1)n-(3a-11)e+2a-10,
\]
which is guaranteed by the chosen lower endpoint for \(n\). The mixed and ordinary bins are nonnegative by these sizes. Bands of length zero are omitted.

## The actual graph with one mixed row

Retain the \(b\) distinguished second-coordinate vectors \(y_j\) and first vectors \(t_j^u e_1+t_j^{2u}e_2+e_3\), as in the earlier family proof. Let \(\beta(y_j)=1\). Divide the basis labels into two groups A, B, with exactly \(u\) selected labels in A, and put at least one unselected label in B. Let \(F\subset B^*\) be the span of their two indicator covectors, so it contains \(\beta\). Add \(b-2\) pairs with first factor \(e_0\) and second directions spanning \(F^\perp\). In \(G-1=a-5\) additional rows retain the \(b-1\) eigenpairs \(e_l+\theta e_2\) with second eigenvectors of a map \(M_l:B\to\ker\beta\), giving
\(H_l=-Q_2M_l+c_l\beta\).
In the remaining extra row \(l_*\), use eigenpairs \(e_{l_*}+e_0+\theta e_2\) for a map \(M:B\to\ker\beta\), and one mixed pair
\[
         (e_{l_*}+e_2,Y),\qquad Y=(I-M)^{-1}g_0,\quad \beta(g_0)=1 .
\]
Then \(H_{l_*}=-R-Q_2M+c_*\beta\), and the mixed radial equation is \(c_*=R(Y)-Q_2(g_0)\). This extra mixed pair exactly restores the radial count after removing one \(R\)-annihilator pair. Thus there are \(r\) radial pairs and their common annihilator has the exact dimension \(E=2b+a-3\): its free coordinates are \(R\in F\), arbitrary \(Q_1,Q_2\), and the \(G-1\) ordinary \(c_l\)'s, with \(H_3\) determined by distinguished radial equations. The actual mixed normal condition at a selected label \(i\), using \(R(y_i)=0\), is
\[
                       Q_2(g_0+M y_i)=R(Y).
 \tag{2}
\]
This is a separate literal condition at every selected label, not merely membership in a quotient code.

## Normalize near the Fourier nodes

Use the degree-\(<u\) evaluation code on the \(n\) selected nodes as Gale right kernel. First take generic distinct nodes with distinct \(u\)-th powers, with outside \(u\)-th powers avoiding those selected. The same division as in the preceding Fourier proof gives, for \(p(z)=\prod_{\rm selected}(z-t_i)\),
\[
 P_j(z)=p(z)(z^u-t_j^u)S_j(z),\qquad \deg S_j<e .
\]
The singular first-factor equations have zero \(R\) right-hand side because the distinguished first vectors have no \(e_0\) component. At an owned column the separate \(Q\)-vanishing guarantees the double root needed for this product division. The polynomial \(Q_{2j}\) is the highest \(u\)-block of \(pS_j\) (obtained from \(P_j/(z^u-t_j^u)=Q_{1j}+(z^u+t_j^u)Q_{2j}\)). For owned columns retain only the necessary constraint \(Q_{2j}(t_j)=0\) on \(S_j\); this gives a possibly larger space than the true normal equations, which is safe for an injectivity witness.

Specialize these **normalized variables**, not the unnormalized tangent matrix, to \(p(z)=z^n-1\) with distinct marked \(n\)-th roots. The retained constraint becomes \(S_j(t_j)=0\), since \(Q_{2j}=z^{u-e}S_j\) at the limit. It is a nonzero constraint on \(S_j\), so its solution space can be parameterized continuously near the limit by solving for the constant coefficient. When \(e=0\) all \(S_j\) vanish without it. The polynomial \(R_A\) vanishes at the \(u\) selected A nodes and is zero. The polynomial \(R_B=p_B T\), where \(p_B\) is the product over the \(n-u\) selected B nodes and \(\deg T<e\), parameterizes all remaining \(R\) values continuously also at the limit. These formulas make sense even when some selected \(u\)-th powers coincide at the limiting roots. No ordinary-normal dimension or tangent-rank assertion is made at that degenerate actual-pair specialization. A full rank minor of the normalized graph test there persists to distinct generic \(u\)-th powers, where all actual kernels are represented by these normalized variables.

## Recover \(R\) and all bands

When \(e=0\), \(R_B=0\) and there are no \(S_j\)'s, so nothing remains. Suppose \(e>0\). Use (2) at the limiting roots with the left side using only Fourier exponents \(\ge e+1\) except possibly the one-step spills from owned columns. This is achieved by packing its assigned bands into exponent slots \(e+1,\ldots,n-1\). Ordinary rows use slots \(u,\ldots,n-1\). Put each outside band in its entire interval and each owned band with its bottom coefficient one position before its allocated interval, exactly as in the earlier family proof. A shift to a desired exponent is an actual scalar multiplier \(t_i^q\), where negative powers are also allowed since nodes are nonzero. Every resulting \(Q_2\)-monomial at the limit has exponent in \([0,n-1]\); hence equality at the roots tests ordinary coefficients there. For generic nearby nodes the multipliers and evaluation-code quotient are continuous rational expressions (Vandermonde interpolation).

The first \(e\) coefficients in (2) therefore give the first \(e\) coefficients of \(R(Y)=\beta_B(Y)R_B\). Take \(\beta_B(Y)\ne0\). These coefficients determine \(R_B\), as \(p_B(0)\ne0\) and \(\deg T<e\); hence \(R=0\). The rest of the mixed and ordinary bins now kill all \(S_j\)'s by the same right-to-left spill argument. This proves injection in the normalized limiting test.

To realize the mixed graph choices without confusing \(Y\) with an independent variable, prescribe \(V_i=g_0+M y_i\) at selected labels for the Fourier multipliers, adjusting its own-coordinate coefficient to make \(\beta(V_i)=1\). This adjustment does not affect the retained ordinary own-column condition. At formal \(\beta_B(Y)=1\) the required rank minor is nonzero at these choices. Inside the same affine parameter space it is therefore possible to choose the \(V_i\)'s also with the \(n\) vectors \(y_i-V_i\) independent in \(\ker\beta\): this is a nonempty open condition since \(n<b\). Choose an outside \(y_j\) in group B, impose \((I-M)y_j=g_0\), and complete the map \(I-M\) to an invertible map preserving \(\beta\). Indeed its selected columns are \(g_0+y_i-V_i\), independent together with \(g_0\), and can be completed by vectors with \(\beta=1\). Then \(Y=y_j\), so the required \(\beta_B(Y)=1\) really occurs. The desired nonzero rank and \(\beta_B(Y)\ne0\) persist on opens, which also intersect the simple-spectrum requirements for the actual eigenbasis pairs. Likewise ordinary row multipliers are freely prescribed through \(M_l y_i\) after adjusting the own coordinate to enforce \(\beta=0\).

This realizes the block at genuine distinct nearby nodes. Its exact rank test persists for generic actual pairs; perform the finitely many blocks on disjoint coefficient rows and label sets. The genuine Gale correspondence proves full original tangent rank, followed by the standard integer-grid interpolation. The construction has \(d=b-1\) unbounded and covers all corresponding \(c\) for sufficiently large \(b\), for every \(a\ge5\), but makes no claim for arbitrary normal dimension or the entire H3 region.
