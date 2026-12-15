# Narrow adjacent layer via quadruple shared pivots

**M.** In the strict adjacent \(E=2b-1\) layer, write \(n=a-2,\ N=b-1,\mu=2c-r-n^2\), and \(t=2\mu-n\). The actual derivative construction now proves the layer whenever \(n\ge3\) and \(n\ge2t\). This gives every admissible \(c\) for \(N\ge2n+3\), and widens the explicit coverage of h3-narrow-adjacent-diagonal-slope. The remaining \(n<2t\) is not asserted.

Use all the notation and true equations of h3-all-mixed-t-wide and the tall generic diagonal-slope lemma of h3-narrow-adjacent-diagonal-slope. Only consider \(t\ge2,\ 2t\le n<3t-2\), since the other cases are covered there. This interval forces \(t\ge4\), \(N<3n\) by criticality. One large component has \(d=s=t,\lambda=\mu+1=t+r_0,\ f=1,\ r_0=(n-t+2)/2\). Hence \(t/2<r_0<t\), \(n=t+2r_0-2\), \(m_0=t+r_0-1\), \(M=r_0+\lfloor(2r_0-3)r_0/t\rfloor\). The ordinary components are unchanged and are covered at all widths as in the slope manuscript. Take the stationary label in the large component and a moving carrier outside. The exterior-span proof is valid since \(n\ge2t\), \(D=(t(N-n)+\lambda+t)/2>\!t\), and \(D\ge\lambda\) from \(N-n\ge1\), \(\lambda<2t\). Use one raw recipient per noncarrier and the usual full and partial mixed blocks, padding by dummy columns only if necessary.

## Marked allocation, including quadruples

If \(M\ge m_0\), assign each marked pivot one mixed receiver and keep its \(r_0\) tall rows including its own. If \(M<m_0\), the following arithmetic provides enough full mixed recipients for a disjoint grouping:
- If \(3r_0\le2t\), then \(2m_0\le3M\). Use \(m_0-M\) triples and singletons as in h3-all-mixed-t-wide, with two receivers per triple. The inequality follows because \(3M-2m_0=r_0+3\lfloor(2r_0-3)r_0/t\rfloor-2t+2\) is increasing in \(r_0\), and at \(r_0=\lceil(t+2)/2\rceil\) it equals 3 if \(t\) is even and 8 if odd.
- If \(3r_0>2t\), then \(4r_0\le3t\) and \(3m_0\le4M\). Use \(m_0-M\) quadruples and singletons, with three receivers per quadruple. For \(t\ge11\), if \(r_0>3t/4\) then \((2r_0-3)r_0/t>9t/8-9/4\ge t-1\), contradicting \(M<m_0\). To see \(3m_0\le4M\), use
\[
 4M-3m_0=r_0+4\lfloor(2r_0-3)r_0/t\rfloor-3t+3.
\]
For \(r_0>2t/3\) and \(r_0<t\) this is greater than \(11t/9-13>0\) when \(t\ge11\). The only cases \(4\le t\le10\) with \(M<m_0\) and \(3r_0>2t\) are \((t,r_0)=(4,3),(7,5),(8,6),(10,7)\), each satisfies both claims by substitution.

For a quadruple \(i,j,k,l\) of marked moving pivots, use unit moves \(A,B,C,A+B+C\) respectively. Include each marked own row, and also retain the row at \(z_l\) for \(i,j\). Their own rows first kill \(A(z_i),B(z_j),C(z_k)\). At \(z_l\), two comparisons with the shared sum and the stationary row are
\[
 x_i^t(B+C)(z_l)=0,\quad x_j^t(A+C)(z_l)=0,\quad
 x_0^t(A+B+C)(z_l)=0 .
\]
Each form at \(z_l\) lies on its own radial line; these three equations generically kill all three values. To show the determinant is a nonzero open condition, choose the three support planes with a common radial direction \(g\in x_l^\perp\) nonzero on \(x_i,x_j,x_0\), and choose each recipient's own first marks to annihilate \(g\). The scalar matrix then has rows \((0,1,1),(1,0,1),(1,1,1)\) up to nonzero row factors and is nonsingular. This is only a witness to nonvanishing of that determinant in the same irreducible parameter space; all pad-rank, contraction, and distinctness opens may be intersected, not imposed on the common-direction specialization itself. Across different quadruples/triples this first step does not use any other's retained non-own outside rows; only each quadruple's shared label comparisons enter, so all marked \(L_l(z_l)=0\) simultaneously.

Now choose disjoint sets \(T_A,T_B,T_C\) of fresh tall nodes all outside the four marked nodes, of respective sizes \(u_A,u_B,u_C\) satisfying
\[
 u_A,u_B\ge1,\quad u_C\ge0,\quad u_A,u_B\le t-r_0,\quad
 u_C\le t-r_0-1,\quad u_A+u_B+u_C=r_0-1 .
\]
They exist since \(r_0\ge3\), \(4r_0\le3t\). There are enough fresh nodes since \(\lambda-4=t+r_0-4\ge r_0-1\). The private \(r_0\) retained rows at \(i\) (and likewise \(j\)) force \(r_0\) roots of \(A\): include its own and shared root and all \(T_B\cup T_C\) (at most \(r_0-2\) because \(u_A\ge1\)), and complete arbitrarily avoiding \(T_A\). At \(k\) its \(r_0\) private rows plus the already killed shared value force \(r_0+1\) roots of \(C\); include its own and shared root and \(T_A\cup T_B\), complete avoiding \(T_C\). All such rows are now genuine vector zeros by radial and the corresponding first evaluation, since the comparison terms have been killed globally. The final \(r_0-1\) rows at \(l\), at the nodes in the three sets, kill the missing summand in \(A+B+C\). Distinct tall first marks give independent evaluations on each relevant radial line generically. Thus the final counts of distinct roots are \(r_0+u_A,r_0+u_B,r_0+1+u_C\), all at most \(t\) and summing to \(4r_0\). Independence of these imposed roots follows from exterior contraction on each true receiver, exactly as for triples.

## Unmarked rows with the sharp bin argument

The original bin proof used the unnecessarily strong minimum-slot bound \(\lambda-t\ge t+r_0\). Instead a partially surviving block of size \(s_j\) has exactly \(t-s_j\) known roots (including the auxiliary final-block roots if any), so its allowed slots number \(\lambda-(t-s_j)=r_0+s_j\). In one bin greedily closed when it first reaches \(r_0\), the blocks before the last have total dimension \(<r_0\). For any subset of them, the union of their permitted slots therefore already suffices; for a subset including the last block of size \(s_\mathrm{last}\), the total is \(<r_0+s_\mathrm{last}\), no greater than the last's own permitted slots. Truncated last bin also satisfies this. Thus ordinary matching Hall allocates distinct eval slots for every block within a bin without any gate on other root intersections. Exterior contraction witnesses actual independence, then linear row-space Hall–Rado and raw substitution recovery are unchanged. This also re-proves the old bin step when \(\lambda\ge2t\).

## Carrier with single- and two-window bounds

Retain the notation \(A_c\) for the possible last-block ambiguity and \(K_c\) for the number of complete carrier blocks. Put \(S=K_ct+A_c\le\max(0,Nt-(n-1)\lambda)\), with \(A_c<t\). The scalar budget still gives \(S\le C-B\). Criticality gives \(2tN\le2n^2+5n+2-t\), so
\[
 Nt-(n-1)\lambda-D
 =\tfrac12\big(t(N+n-1)-(2n-1)\lambda\big)
 \le (n-t+2)/2=r_0<t .
\]
When \(N=n+1\) there are no carrier blocks or ambiguity: \((n-1)r_0\ge2t\) implies \((n-1)\lambda\ge Nt\). Suppose \(N\ge n+2\); then \(D\ge2t\) and \(D\ge\lambda\). The slope lemma identifies the rank of each sum of windows modulo \(B_*\) with its dimension truncated at \(C-B\), since even one window surjects on the tall evaluations. The last mixed block is injective at the carrier modulo \(B_*\) on a nonempty open: its window has \(\min(D,C-B)\ge t\), as \(C-B=h+\lambda\ge\lambda\). The carrier leading coefficient therefore gives an ambiguity image of dimension \(A_c\).

Any two distinct cyclic windows have at least \(t\) labels in one and not the other. Their polynomial window-space sum has dimension at least \(D+t\), by Vandermonde independence on the union until reaching the ambient dimension (intersection is the polynomials vanishing on that union). After subtracting ambiguity, Hall–Rado holds for a single window since \(D\ge2t\), and for two or more because \(D+t\ge S\). In both use the minimum with \(C-B\ge S\), so clipping a lower bound does not hurt the required threshold. Exterior multilinearity and the actual leading coefficient finish. No abstract independent-block assumption has been introduced.

## Explicit width corollary

If \(N\ge2n+3\), the critical bound \(t\le(2n^2+5n+2)/(2N+1)\) implies \(t<(n+1)/2\), because
\[
        (4n+7)(n+1)-2(2n^2+5n+2)=n+3>0.
\]
Thus the simple uniform gate is \(n\ge3,\ b\ge2a\). The theorem itself only requires \(n\ge2t\), often strictly sharper than this corollary.
