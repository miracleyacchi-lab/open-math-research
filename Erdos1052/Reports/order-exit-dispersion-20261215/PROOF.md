# Prime-index order-exit dispersion and protected small-vertex peeling
2026-12-15 JST. Exact odd-a H2, prime e/4=q (q>=11). Two new unconditional necessary inequalities for all actual solutions in this branch; neither excludes general q or bounds X absolutely. Part I elementary; Part II uses explicit Matveev. No Lean/kernel/official closure.

## 1. Setting
Write e=4q with odd prime q!=5, so e>=41 and q>=11. Let X=sum binary five-charge, Y=floor(X log_2 5), Y<3X. Source 5^4+1=626 supplies fixed root 313 owning 157,79; height 6 and abundance 320/313. The remaining packet is
 Q=(5^e+1)/626=Phi_(2q)(625).
It is odd, 5-free, and its distinct ordinary true roots have order ord_p(5)=8q, hence p=1 mod8q. This follows from unique supply: any smaller half-order 4 would give a root of 626, already supplied. Let H=Y-6, K=#positive own w in the packet, d=H-K. Each row has p+1=2^h5^w prod(child labels), h>=1,w>=0. Define L=ord_(4q)(5)=ord_q(5), 1<=L<=q-1<e and 4q |5^L-1. Retain the root-connected congruence set G of vertices with every label on their root path 1 mod8q. A boundary vertex in G has at least one child outside G. For a vertex in G that is not a boundary, h=1 and
 5^w=(p+1)/(2 prod children) =1 mod4q,
so L|w. This includes leaves; therefore every positive low-charge vertex with w<L is outside G or a boundary vertex of G. Use 3-clean parity only if desired; no parity restriction is needed below.

## 2. Low-prefix reachability, cardinality and width (elementary)
For ANY integer 1<=u<=L, cut each vertex of own charge w>=u to -1 (ignore its descendants). A positive marked vertex is visible if its own w<u and every strict ancestor has w<u. Let b=b(u) count these visible positive marks, each of which is an exception (outside G or a boundary). Sort their weights w_1<=...<=w_b, ties arbitrary. In the truncated forest retain only first j of these low positive marks, cutting the others as well; preserve zero marks whenever visible. Let F_j be 626 times resulting root product and S_j=sum_{i<=j}w_i. Hidden low marks under a high cut are never exposed, hence any minimal cut frontier at intermediate j has w>=w_(j+1) (or >=u when j=b). Consequently
 F_j=1 mod 5^(w_(j+1)), j<b; F_b=1 mod5^u.
Each F_j even. At most d+j visible height, since d=sum(h-1_{w>0}) on the original packet and only j positive marks can contribute. Row magnitude bound |2^h5^w prod x-1|<=3^h5^w prod |x| holds for odd nonzero integer child values. Thus |F_j-1|<5^(S_j+d+j+5) (626*3^t+1<5^(t+5)). Nonzero F_j-1 gives w_(j+1)<=S_j+d+j+4. Hence for T_j=S_j+d+j+5, T_(j+1)<=2T_j, T_0=d+5; at the final cut u<T_b. In particular
        u <= (d+5) 2^b(u).                              (A)
At u=L this yields the all-size bound
        X<=e=4q<=5^L-1<=5^((d+5)2^b(L))-1.
Conditional absolute if d and b(L) are bounded. For a complete G (no exits), b=0, so L<=d+5 and e<=5^(d+5)-1; this directly excludes complete cuts whenever log_5(e+1)>d+5, including a logarithmic near-maximal sequence log_2(e)/Y->1 with d=o(Y).

A stronger width-sensitive version: in the same visible cut, replace multipliers 5^w of low visible positive marks by z^w and evaluate the high cut holes as -1, forming P(z)=626 times root product. P(5)=1 mod5^u, every coefficient of P even, norm <=626*3^(d+b), using the polynomial row norm comparison. Let r=r(u) count terminal marks in the ancestor order on these b marks. The support of P is a subset of the degrees of order ideals, whose number I<=2^b and, for r>=1, I<=(1+b/r)^r by partition into ancestor chains. For r=0, I=1. The protected prefix carries of P-1 at base5 have u consecutive odd integral coefficients, using the forward recurrence r_i=(r_(i-1)-coeff_i(P-1))/5, starting 0. Their sum of absolute values is at most ||P-1||/4. Splitting into geometric intervals at nonzero polynomial positions, exactly as previous multiscale-parent proof, gives
 u <= (1+I) log_5(1+||P-1||) <= (d+b+5)(1+I).          (B)
Thus at u=L, bounded r gives L=O_r(Y^(r+1)), with no bound on b, the number of unmarked rows, or any side subtree. If ord_q(5)>=q^eta for fixed eta>0 and q grows faster than every power of X, then r(L) must tend to infinity. In particular bounded width is impossible in the logarithmic near-maximal range with such large multiplicative order. No generic lower bound of this type on ord_q(5) is assumed.

If log_2 e>=delta Y for fixed delta>0 and r(L)<=r0 fixed, then L<=C_(r0,delta)(log_2 q)^(r0+1), by (B). Thus among q<=Z in this restricted regime, at most O_(r0,delta)((log Z)^(2r0+2)) possible prime indices: each must divide some 5^k-1 with k<=C(log_2 Z)^(r0+1), and the number of distinct prime divisors of the product is <=sum k log_2 5. This is a size-tier counting result, not an exclusion of all q or any claim about the density of actual solutions.

## 3. Small-vertex count from exact abundance (Matveev)
Let R=5^X/2^Y. The ordinary abundance F of the NONBASE five packet obeys exactly
 F(1+5^-e)=313/(160 R)=:B.
In particular B>F>=1. For any prefix of its ascending ordinary labels define F_i as product (p+1)/p, with F_0=1. Then Lambda_i=F_i/B-1<0, never zero. This protection also follows from the isolated fixed 313 root: neither numerator nor denominator of any nonbase abundance factor has 313, by unique supply. Let m be the number of its labels strictly below 8q (all outside G), p_1<...<p_m, use only these in the prefix. For i<m set b_i=p_(i+1), at i=m set b_m=8q. Every omitted packet label >=b_i, and total ordinary rows <=Y. Since b_i<=8q=2e and 5^e>=2e,
 |Lambda_i|=1-F_i/B <= ln(B/F_i)
          =ln(1+5^-e)+sum_omitted ln(1+1/p)
          <=5^-e+Y/b_i <=2Y/b_i.                     (C)
No restriction on number/size of remaining, large outside vertices or branches.

Let ell=1+ln(4X+4), z_i=6+sum_(j<=i) ln(p_j+1), C0=10^12. Apply Matveev rational degree-one positive product bound to 2,5,(160/313)F_i with exponents -Y,X,1, B0=4X+4; height parameters 1,2,z_i, since ln313<6 and h(F_i)<=sum ln(p_j+1). The three-base coefficient 1.4*30^6*3^4.5*2<C0; all bases positive and Lambda_i nonzero, omit trivial bases if necessary. Thus
 |Lambda_i| > exp(-C0 ell z_i).
From (C),
 ln b_i < C0 ell z_i + ln(2Y).
For i<m, z_(i+1)=z_i+ln(p_(i+1)+1)<(C0 ell+1)z_i+ln(4Y)<=2 C0 ell z_i,
using Y<3X, ln(4Y)<=2ell, z_i>=6. Hence z_m<=6(2C0 ell)^m. At i=m,
         ln(8q) < 6(2 C0 ell)^(m+1).                 (D)
This gives a conditional subexponential-in-X upper bound on e if m is bounded, even with arbitrarily many larger outside vertices, or many complete-cut rows. In particular m=0 yields e< exp(12C0)*(4X+4)^(12C0), i.e. a polynomial bound with explicit huge constant. More generally if ln e>=delta X for fixed delta>0, then m >= (1-o(1)) ln X/ln ln X. These m vertices are all nonroot and outside G; they need not have different boundary ancestors. The same peeling works with any real cutoff Z<=8q in place of 8q and m=#labels <Z (provided Z>=3), giving ln Z<6(2C0 ell)^(m+1). Hence the bound is a small-label distribution theorem, not a mere total exception count.

## 4. Scope and provenance
The elementary result concerns reachable low-own-charge exceptions, whereas (D) concerns small-label exceptions; they need not coincide and must not be added as disjoint counts. Both hold for every q in this prime-index branch regardless of size. Neither proves that d, b, r, or m are bounded; arbitrary outside subtrees may meet all requirements. No absolute X/e/a bound or H2 proof, no Lean certification. The threshold and constants are conservative.

- Earlier row congruence and complete cut order cap: https://github.com/miracleyacchi-lab/open-math-research/tree/145801edfe9ce10e215b6645a052fd5e8473fba8/Erdos1052/Reports/row-frontier-divisibility-20261215 and local frontier_exit_obstruction/PROOF.md.
- Earlier protected prefix carry: https://github.com/miracleyacchi-lab/open-math-research/tree/b1232360d64048aea8046c70d57c418829a28dae/Erdos1052/Reports/multiscale-parent-loss-20261215
- Prior near-maximal prime-index reduction: https://github.com/miracleyacchi-lab/open-math-research/tree/81da4e9bc01cadcedb7978dd23d4e143d9551953/Erdos1052/Reports/divisor-lattice-budget-20261215
- Matveev as stated in Theorem 3 of the paper "On the x-coordinates of Pell equations that are sums of two Padovan numbers", https://link.springer.com/content/pdf/10.1007/s40590-021-00312-8.pdf#page=5 (live checked). The theorem is a dependency, not verified numerically by the checker.
