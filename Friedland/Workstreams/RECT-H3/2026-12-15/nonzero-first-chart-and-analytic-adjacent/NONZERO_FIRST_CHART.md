# Exact repair of the minimal-alpha remainder gap by nonzero first charts

**M.** For every \(a\ge2k+3\), \(k\ge2\), \(b\ge100a^5\), all strict critical formats in the above-center strip
\[
        d=k(b-1)+\delta,\qquad k\le\delta\le k(a-k-2)-1
\]
have full actual tangent rank, with no congruence assumption on \(c\). The only cases not already handled by that strip's earlier proof had
\[
 \alpha=k(a-1)-\delta,\qquad
       k(k+1)+1\le\alpha\le(k+1)^2,\qquad
       p=\lfloor(\alpha-1)/(k+1)\rfloor=k,
       \qquad k\nmid e_{\rm tot}.
\]
This proof supplies exactly the missing \(e=1\) local block and uses at most \(k-1\) such blocks. It is not a full H3 proof or a universal intermediate-normal proof.

## Actual \(e=1\) block

Put \(n=(k+1)u-1<b\) with \(u\) divisible by \(k\), \(h=n-u\), and require \(E\le\alpha n\). Set \(G=a-k-3\) and
\[
 q=\max(1,k(k+1)-\delta-1),\qquad f=\delta+q+1.
\]
Then \(1\le q\le G\) and \(f\ge k(k+1)\). Indeed the upper bound on \(\alpha\) gives \(\delta\ge k(a-1)-(k+1)^2\), hence \(k(k+1)-\delta-1\le k(2k+4-a)\), at most \(G\) for \(a\ge2k+3\). Use \(b\) distinguished second-basis labels and first charts \((w(t_i),t_i^u,\ldots,t_i^{ku+u},1,0,\ldots)\). For the selected \(n\) nodes take all the \(n\)-th roots of unity, whose \(u\)-th powers are distinct since \(\gcd(n,u)=1\); take outside powers distinct from these. Let \(F\) be the span of \(f\) group indicators of the second basis. Give every group at least one and at most \(u/k\) owned labels. This is possible: \(f\le n\) by the block sizes used below and \(f(u/k)\ge(k+1)u>n\). The \(R\)-list of a Gale-kernel candidate is degree \(<u\) independently on each indicator group, with the same polynomial throughout each group.

Add \(b-f\) annihilator pairs in row \(e_0\) and use \(G\) extra graph rows with \(b-1\) eigenpairs each. All graph eigenpairs use the vector combination \(P=Q_{k+1}+\lambda R\) as source, for a scalar \(\lambda\) chosen below. In \(q\) of those rows add the mixed pair to fix the scalar graph coordinate, so that each mixed normal graph test is zero pointwise. The actual pair count is \(b+(b-f)+G(b-1)+q=r\), and the exact common radial dimension is \(E=(k+1)b+f+G-q\), as in the other high-normal strips. The remaining scalar graph coordinates are ordinary code-quotient rows. Each graph coefficient at the owned label remains freely adjustable since \(P\) vanishes at that label on its own second column.

## Pick \(w\) so every owned column adds \(k-1\) genuine R cuts

Partition the coefficient indices \(0,\ldots,u-1\) into \(k\) equal contiguous chunks, with separators \(\tau_h=(h-1)u/k-1\) for \(h=2,\ldots,k\). Use the first-chart polynomial
\[
                    w(z)=\sum_{h=2}^k z^{hu-\tau_h-1}.
\]
At a fixed owned second column \(j\), write \(t=t_j\), \(R(z)=R_{g(j)}(z)\), so \(R(t)=0\). As usual put
\[
 B(z)=\frac{\sum_{l=1}^{k+1}(z^{lu}-t^{lu})Q_l(z)}{z^u-t^u}.
\]
The triangular block transform identifies \(B\) of degree \(<(k+1)u=n+1\) with the \(k+1\) lists \(Q_l\) of degree \(<u\). At any other node \(z\) its value is \((w(t)-w(z))R(z)/(z^u-t^u)\). Supply value zero at \(t\), a necessary own condition. Thus \(B=T+(z^n-1)S\), where \(T\) is the unique degree-\(<n\) interpolant of these values and \(S\) is scalar. For an outside column the same formula holds with the \(n\) nonexceptional node values and arbitrary scalar \(S\).

For an owned \(j\), \(Q_l(t)=0\) for all \(l\) iff all width-\(u\) blocks of \(B\) vanish at \(t\), equivalently the partial cumulative evaluations \(C_h(B)=\sum_{\ell<hu} B_\ell t^\ell\) vanish for \(1\le h\le k\) (the total already vanishes). For the scalar \(S\) term, \(C_h((z^n-1)S)=-S\) independently of \(h\). Thus \(C_1\) sets the unique \(S\), and the other conditions are the differences on \(T\).

Here is the sign-and-wrap calculation. For a monomial \(w(z)=z^p\), \(p=m u-\tau_m-1\), let \(P_p\) be the residue \(u^{-1}p\bmod n\) in \(0,\ldots,n-1\). At nodes \(z\ne t\), its quotient is
\[
 -t^{p-u}\sum_{0\le j'<P_p}(z/t)^{u j'} .
\]
At \(t\) the product with \(R(t)=0\) already gives the required zero. Consequently the coefficient of \(-t^{p-u} R_\ell t^\ell\) in \(C_h(T)\) is the count
\[
 N_h(\ell)=\#\{0\le j'<P_p:\ (u j'+\ell)\bmod n<hu\}.
\]
For \(0\le\ell\le u-2\), write \(m_\ell\equiv u^{-1}(-\ell-1)\bmod n\). Then
\[
 N_h(\ell+1)-N_h(\ell)=
       \mathbf1_{m_\ell<P_p}-\mathbf1_{(m_\ell+h)\bmod n<P_p}.
\]
The wrap case \(m_\ell=n-j'\), \(1\le j'\le h\), would require \(\ell=u j'-1\), impossible in the range. A positive step requires \(m_\ell=P_p-j'\), \(1\le j'\le h\); that gives \(\ell\equiv\tau_m+(j'-m)u\pmod n\), attainable in the range only at \(j'=m,\ell=\tau_m\) because \(n=(k+1)u-1\). Hence, modulo the total \(R(t)=0\), \(C_h(T)\) for this monomial is zero if \(h<m\) and otherwise exactly the nonzero scalar \(-t^{p-u}\) times the tail above \(\tau_m\). Summing the monomials and subtracting successive cumulative equations therefore gives precisely the \(k-1\) prescribed tail vanishings. Together with \(R(t)=0\), each of the \(k\) chunks of \(R\) vanishes separately at every owned node in its indicator group. The chunk length is \(u/k\); by the group counts these constraints have rank \(k\) per owned label, giving total \(R\)-dimension \(f u-kn\). There are \(b-n\) further scalar \(S\)'s, one at each outside column.

## Graph incidence on the enriched candidate space

Each column's high \(Q_{k+1}\) is an affine-linear function of its \(R\)-polynomial plus an outside scalar times \(z^{u-1}\), because the top \(u\)-block of \((z^n-1)S\) is \(z^{u-1}S\). Define the polynomial on each column \(P_j(z)= \lambda R_{g(j)}(z)+Q_{k+1,j}(z)\). This list is an injective representation of the candidate for generic common \(\lambda\). Indeed choose one column per group and project its \(P_j\) polynomial off the top coefficient. The leading map in \(\lambda\) is the projection of \(R_g\), injective on the permitted \(R_g\)-space: a polynomial proportional to \(z^{u-1}\) cannot vanish at the group's nonzero owned node. Thus the projected minors are generically injective on each \(R_g\), regardless of its column's scalar \(S\). If every \(P=0\) this kills \(R\) then outside \(S\).

For fixed nonzero remaining variables, let \(z\) be the number of common zeros of its \(P\)-list at selected labels. As the own \(P_i(t_i)=0\), adjusting each multiplier at its own column is invisible. In ordinary rows the genuine graph outputs therefore impose \(h\) independent conditions modulo the evaluation right code (support size \(n-z\), with \(z<u\)); in each mixed row they impose \(n-z\) independent conditions. The total is \(T-qz\) with \(T=Gh+qu\). If \(z=0\), the candidate projective dimension is \(N_0-1\), \(N_0=fu-kn+b-n\), and \(N_0\le T\) is exactly \(E\le\alpha n\). If \(z\ge1\), vanishing at one fixed node determines every outside scalar \(S\) from \(R\), and hence candidate dimension is at most the \(R\)-dimension. This is \((f-k(k+1))u+k\le Gh\): the coefficient gap
\[
 kG-\{f-k(k+1)\}=\alpha-k-q-1\ge k(k-1)
\]
absorbs constants at these block sizes, since \(q\le k\). Finally \(T-qz\ge Gh\). Each zero-set incidence is therefore nondominant by the projective dimension subtraction. The genuine eigenbasis graph parameters freely realize the multiplier columns up to their invisible own-coordinate adjustments; the rank-open witnesses intersect the required spectral opens. Consequently this is a full actual Gale block, without replacing any normal row by a numerical proxy.

## Fill the exceptional global residue

Write \(e_{\rm tot}=kM+r_0\) with \(0<r_0<k\). Use \(M\) standard \(e=k\) blocks of the previous exact-budget theorem and \(r_0\) of the new \(e=1\) blocks. For standard blocks choose \(u=\lceil Lk/\alpha\rceil\); for the latter choose the smallest multiple of \(k\) at least \(L/\alpha\). Then \(E e_i\le\alpha n_i\) in each case with \(n_i=(k+1)u_i-e_i\). At \(b\ge100a^5\) every such \(n_i<b\) by the cap \(e_i\le k<\alpha/(k+1)\), and the \(e=1\) blocks have \(n_i\ge f\) and enough room for the eigenpair and graph construction. There are \(M\le2a\) regular blocks and the extra rounding cost above \(L e_{\rm tot}/\alpha\) is less than \(2a+k^2\).

Write \(X=a-k-1,\ C=a-k-2+\delta\). Since \(r=Xb-C,\ E=(k+1)b+C\), the critical slack obeys
\[
 (k+1)\sigma
    =b\{\alpha X-(k+1)e_{\rm tot}\}-C(\alpha+e_{\rm tot})
    \ge b-C(\alpha+e_{\rm tot})\ge b/2 ;
\]
the braces are a positive integer by strict \(r/E<X/(k+1)\), and \(C(\alpha+e_{\rm tot})\le2a^4\). Thus
\(\sigma/\alpha\ge b/[2(k+1)\alpha]\ge50a^2\), more than all rounding costs. Hence the proposed \(u_i\)'s sum to at most \(c\), since \(c-L e_{\rm tot}/\alpha=\sigma/\alpha\). Fill residual third directions by \(e=0\) blocks from the previous theorem. This gives the exact global \(r,c\) counts. All block minors hold simultaneously on generic actual pairs; the true tangent span follows by Gale correspondence and the existing integer bridge.

This closes the minimal-\(\alpha\) remainder obstruction at the stated wide size without cross-block exchanges or a finite experiment in \(k\). It does not claim to solve neighboring moderate residues outside the high-normal strips.
