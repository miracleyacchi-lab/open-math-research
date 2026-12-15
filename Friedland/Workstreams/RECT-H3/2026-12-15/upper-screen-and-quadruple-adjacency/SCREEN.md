# Exact proof-gate screening above the first Fourier center

**M.** In strict rectangular H3 let \(d=E-L=b-1+\delta\), \(1\le\delta\le a-4\), \(\alpha=a-1-\delta=2L-E\). The full actual tangent conclusion holds whenever \(\alpha\ge88\), without width or rounding hypotheses, and more generally whenever the exact integer gate below holds. **M + finite arithmetic screening:** Combine the gate with the two-class and affine plain-receiver theorems. In the entire interval \(b\le d\le L-4\) (equivalently \(\alpha\ge4\)), the only formats outside these proof routes lie in a list of 877, with \(6\le a\le34\), \(a\le b\le35\), \(c\le699\). The list is not a statement of mathematical exceptions to H3; additional archived methods may cover its members. No extrapolation from sampled ranks is used.

## 1. Flexible partition gate

Use the actual graph of the two-class all-width proof, with \(f=a+1-\alpha\), \(g=a-5\), two ordinary classes of sizes \(m=\lfloor g/2\rfloor,g-m\), and one mixed row. Write \(T=2c-r\ge0\), and partition \(T=\sum e_i\) into positive parts. Let \(v_i\) be the floor or ceiling of \(Le_i/\alpha\). As usual use floors initially, then raise strict floors one-by-one until \(\sum v_i=c\) or none remain, in which case insert plain two-label injective blocks. Write
\[
  n=2v-e,\quad h=v-e,\quad s=Le-\alpha v,\quad D=(fe-n)_+
\]
on a positive block, and use primed letters with \(\chi=-s'>0\) on a strict ceiling. The following inequalities suffice for each used block:
1. \(v>e,\ n\le b,\ mh\ge D\). For strict ceilings also \(m h'\ge D'+\chi,\ b e'\ge2n'\).
2. If \(e=1\), require \(\lceil n/f\rceil<v\) and \(b-n+\min(f,n)-v\ge s\). If \(e>1\), require \(b-2\ge s,\ be-n-v+1\ge s\).
3. For each lower-upper pair, \(n+n'\le b\) and
\[
   \min_{0\le k\le\min(g,h')}\{(g-k)(h'-k)+kv\}>s+\chi-2.
\]

Proof: In the normalized cyclic eigenpair graph place the \(n\) owned labels among \(f\) \(R\)-groups in counts differing by at most one. Then \(\sum_G\min(e,\#G)=\min(fe,n)\). A list \(P_\ell=R+\ell Q_2\) that vanishes identically forces within every group a common degree-\(<e\) polynomial \(S_j\) and makes \(R_G=-\ell\lambda^{-1}z^{v-e}S_j\). The owned conditions cut its dimension to \((e-\#G)_+\). The total dimension is therefore exactly \(D\), sharper than \(fe\) used before. Both vanishing implies the candidate vanishes. Label assignments can be made simultaneously in each of two disjoint blocks using successive round-robin allocations over all groups; remaining labels fill any unused groups since \(b\ge f\).

If exactly one list vanishes, the other class imposes at least \(mh\) independent ordinary conditions and hence kills the projective space of dimension \(D-1\). When neither list vanishes, conditioned on \(R\) the vertical common-zero cost for \(z>0\) is at least \((b-1)z\) when \(z<e\) and \(be-n\) otherwise; the mixed row loses at most \(z\le v-1\), giving the \(e>1\) gates in (2). For \(e=1\) one zero determines all \(b-n\) free scalars and cuts at least \(\min(f,n)-1\) independent occupied \(R\)-group coordinates, because fewer than \(v\) nodes lie in any group and all but the own group had no already fixed vanishing at this node. This gives (2) also for unit parts. After projectivizing, costs trump \(s-1\), so no surviving nonzero candidate has a common zero. Exact individual block ranks and free conditioned code lifts follow.

A dual vector with one ordinary class present costs at least \(N_0-D\) conditions; the dimension of its projective parameter space is at most \(n+(g-m)h-1\). The first line's strict-ceiling gate is precisely enough. A purely mixed vector is excluded by the cost \(be-n\ge n\) for support at least \(e\), and the cost \((b-1)z\) on support size \(z<e\). In the remaining case both classes are active, so the full \(N_0\) upper cost and the affine rank-stratified \(C^tB=D_{\rm fixed}\) transitivity argument of the two-class proof apply. When a class is empty, the exclusion of both one-class and mixed-only would imply no upper dual and so cannot occur on a strict ceiling satisfying the gates; in the gate actually used \(m h'\ge D'+\chi\) already excludes such strict ceilings. In using the pair condition no additional marker is needed: the actual two-source mixed row uses \(V_i=g_0+M_{\rm mix} y_i\), freely variable with \(\beta(V_i)=1\) independently at distinct coordinate labels. The fixing pair is part of the graph and does not require an unused distinguished coordinate. The normalized divided cyclic chart, irreducible actual pair parameter space, actual cokernel identification and global projective incidence are those of the two-class proof. The plain receivers, when used, are its same injective actual two-label graph blocks. All conclusions concern the genuine tangent map, then the ordinary degree bound gives the integer-grid witness.

## 2. Uniform analytic application for \(\alpha\ge88\)

Take \(p=\lceil\sqrt\alpha\rceil\) and parts \(e\in\{p,p+1\}\). Indeed
\[
 T+1>(r-1)(\alpha-1)/(E+1)\ge(a-4)(\alpha-1)/4>p^2
\]
by \(a\ge\alpha+2,\ E+1\le4b,\ r-1\ge(a-4)b\). We have \(p+1\le\alpha/8\): directly for \(88\le\alpha\le99\), and for \(\alpha\ge100\) use \(\sqrt\alpha+2\le\alpha/8\). Therefore \(n+n'+1\le4L(p+1)/\alpha-2p+5\le b+4-2p<b\), so every \(n<b/2\), enough for the block-size and common-zero tests. Also \(v\ge2e,\ h\ge e\) because \(L\ge2\alpha+2\).

To check the class test, use \(e\ge10\) and
\[
 \frac{mh-fe}{e}\ge
 \frac{a-6}{2}\left(\frac{2a-2-\alpha}{\alpha}-\frac1{10}\right)-(a+1-\alpha)
 \ \ge\ .45\alpha-3.8-4/\alpha\ \ge\ .4\alpha.
\]
The middle polynomial is increasing for \(a\ge\alpha+2\) and the displayed value is its evaluation at \(\alpha+2\). Thus \(mh>fe+\alpha\). For transitivity use \(g\ge3p-1\) at \(\alpha\ge88\). If \(k\ge p\), use \(kv\ge2p^2\); if \(k<p\), use
\[
 (g-k)(h'-k)+kv\ge(g-k)(p-k)+2pk\ge2p^2\ge2\alpha.
\]
This proves the analytic theorem.

## 3. Exhaustive finite screening by the proven gates

After §2 and the earlier two-class all-width and affine plain results, all still-untreated \(\alpha\ge4\) must satisfy \(4\le\alpha\le87,\ \alpha+2\le a\le719,\ a\le b<\alpha^2-a+2\), with
\[
\max(b+1,\lfloor (r-1)L/(E+1)\rfloor+1)\le c\le
\min((a-1)(b-1)-1,\lfloor rL/E\rfloor).
\]
These are exact bounds, not numerical truncations. For each \((a,b,\alpha)\) try all \(p\in[1,\alpha]\) with \(p(p-1)\le T_{\min}\). If \(p=1\) take just unit parts. Otherwise \(p,p+1\) always partition any such \(T\): increment \(T\bmod p\) of its \(\lfloor T/p\rfloor\) initially equal parts. Check both floors and ceilings and all ordered pairs independently of \(c\). The minimum in (3) is an exact convex quadratic minimum computed at the two clipped integers surrounding \((g+h'-v)/2\). This certifies 8,462,174,073 strict formats in the remaining proof-gate box. There are 8,229 other formats across 1,742 \((a,b,\alpha)\) triples. For these, enumerate each \(c\) and try the same adjacent-part layouts with their **actually used** floors and ceilings; 7,352 further formats pass. Thus only 877 formats across 454 triples remain outside the stated routes (max \(a=34,b=35,c\le699\)). See the code and log of this arithmetic-only screening. No finite-field tangent rank is asserted for these 877 formats.
