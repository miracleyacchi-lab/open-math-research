# Homogeneous cyclotomic transfer of arbitrary integer residuals
2026-12-15 JST. Continuation of cyclotomic-shadow-cover. No hypothesis of small residual is needed for the divisibility theorem below. Exact residual-index group factorization; nonzero lattice displacement forces a different root-coverage budget from the zero-displacement case. New exponentially strengthened envelope for cuts with insufficient root coverage. Does not prove unrestricted absolute X boundedness.

## 1. Setting
Actual odd-a H2 as in preceding report: e=4 mod8, X>=33, Y=floor(log_2(5^X)), remaining full binary and five forests after removal of 3 and 313->157->79. Their true-root products are (2^a+1)/3 and (5^e+1)/626. Every ordinary prime is uniquely supplied, all true-root products squarefree. More generally take any actual complete quotient Q=(b^N+1)/A, A=b^n+1, N/n odd>=3, b=2,n odd or b=5,n=4 mod8. Q odd, coprime to A,b and the other base c, with all its prime factors ordinary. Row multiplier m_v=2^h_v5^w_v, h>=1,w>=0. D=prod m_v=Q F, F<2. For a nonempty signed +/-1 antichain use preceding notation: G=prod D_v/L(t_v) with D_v whole subtree mass, L(+1)=1,L(-1)=2; d and s are minimum path-amplified b and c congruence depths. The shadow root product Z is odd nonzero, 0<|U|<=A D/(b^d G)<b^(N-d) where U=(AZ-1)/b^d. Let P be the product of untouched true-root primes, so P|Q and P|Z. The exact lattice gives
  U=eps b^j+kA, 0<=j<n, k integer, kappa=d+j<N,
  n|kappa, eps=(-1)^(kappa/n+1).
Here kappa may be zero, in which case d=j=0 and eps=-1. Unlike the previous positive-small-residual theorem, k is arbitrary; neither sign of U nor smallness is assumed.

Set g=gcd(N,kappa) (g=N if kappa=0), M=N/g, lambda=kappa/g, B=b^g, y=eps b^j. Then n|g, g/n odd, M odd, gcd(M,lambda)=1 (including M=1,lambda=0). Define groups
   S_1=(B+1)/A, S_m=Phi_(2m)(B) for m|M, m>1.
All are pairwise coprime and squarefree because their product is exactly Q; each S_m for m>1 is >1. S_1=1 exactly when g=n. Let P_m=gcd(P,S_m) be the product of untouched roots in that group, T_m=S_m/P_m the product of touched true roots.

## 2. Transfer of exact root orders to the residual ratio
For p|S_m, ord_p(B)=2m. To see this, B^m=-1 mod p, so its half-order is an odd-quotient divisor of m. Any smaller half-order would force p into another group factor dividing B^m+1; this violates unique squarefree supply in Q or coprimality with A. For m=1 (if nonempty), B=-1 mod p already. In particular p>m and p is coprime to b,y, and m.

Take p|P_m, so Z=0 mod p. Then b^d U=-1 mod p and
    U/y == -eps B^(-lambda) == (-B^(-1))^lambda mod p.
The first equality uses kappa=d+j and y=eps b^j, the second eps=(-1)^(lambda+1) because g/n odd. When B has order 2m and m odd, -B^(-1)=B^(m-1) has exact order m; gcd(m,lambda)=1. Therefore
    ord_p(U/y)=m.                                    (1)
The ratio is a well-defined unit since U is coprime to p. Write C_m(x,y)=y^phi(m) Phi_m(x/y), the homogeneous integer cyclotomic polynomial. As p does not divide m, exact order m implies p|C_m(U,y). All p in P_m are distinct, so
    P_1 | k,                                         (2)
    P_m | C_m(U,y)  (m>1).                            (3)
Indeed C_1(U,y)=U-y=kA and gcd(P_1,A)=1. In fact gcd(S_1,Z)=gcd(S_1,k): from AZ=1+eps b^kappa+kA b^d and B=-1 modulo S_1, the first two terms vanish. For m>1 only the asserted divisibility, NOT an equality of gcds, is claimed; the specific residual ratio can be one of several primitive m-th roots modulo p.

When k=0, (1) forces P_m=1 for every m>1, recovering the prior low residual coverage (which also used finer original packets). When k!=0, multiplying (2),(3) and using the homogeneous factorization gives the new global integer divisor
    P | (U^M-y^M)/A.                                  (4)
Proof: product over m|M of C_m(U,y)=U^M-y^M; divide the m=1 factor kA and multiply by k. All factors in (2),(3) are nonzero when k!=0; for m>1 odd, a real ratio cannot equal a primitive m-th root. U^M-y^M!=0 since M odd. Consequently total touched-root product
    Q/P >= (b^N+1)/|U^M-y^M|
        >= (b^N+1)/(|U|^M+b^(j M)).                   (5)
This is an exact root-mass requirement for arbitrary signed cuts, not limited to small residual. For k=0 do not use (4),(5) as numeric bounds.

## 3. Group-by-group root coverage without small residual
Let V=|U|+b^j. For m>1, the primitive complex roots of unity give
   S_m>(B-1)^phi(m),  |C_m(U,y)|<=V^phi(m).
Thus for k!=0 (indeed also in the inequality for m>1 when k=0),
   T_m >= S_m/|C_m(U,y)| > ((B-1)/V)^phi(m).            (6)
For m=1 and k!=0, T_1>=S_1/|k|. If |k|<S_1, at least one root in the common-index group is touched. For m>1, V<=B-1 implies at least one touched root per group by strictness of (6). Moreover if V<=B-1 and g>n, then |k|=|U-y|/A<=V/A< S_1, so this additionally touches the common-index group. Denote total number of touched true roots by R. For k!=0,
    V<=b^g-1 ==> R>=tau(N/g)-1+1_(g>n).               (7)
For k=0 the prior stronger count remains valid. The different behavior on S_1 is important: zero displacement can leave common roots untouched; nonzero displacement with small enough magnitude must remove at least one common root if the common group is nontrivial.

Equivalently, without assuming anything on U, any cut with k!=0 and insufficient R in (7) must have
   |U|>b^g-1-b^j,
   b^d G < A D/(b^g-1-b^j).                           (8)
The denominator is positive because g>=n, b>=2, j<n, except g=n=1,b=2 where it can be zero; then use only |U|>0. The gain in (8) is exponential in g-n, rather than the absolute spacing bound A-b^(n-1). For example when b=5,g>=n+1, A/(b^g-1-b^j) <= 2 b^(n-g) (direct inequality: b^g>=5 b^n and b^j<=b^n/5). In this range b^d G <2 b^(n-g)D. No sign assumptions or fixed n required. More generally one can compute each actual S_m and each exact homogeneous value C_m(U,y) and apply (6) without the threshold V<=B-1.

## 4. Deep all-minus cuts: index and residual dichotomy
For a full remaining five forest n=4,N=e,H=Y-6, all-minus cut, s is minimum cumulative h up to a mark (since v2(p+1)=h). Distinct touched root trees require disjoint marked paths, hence R s<=H unconditionally (no parity or small-residual assumption).
For binary n=1,N=a, all-minus, s is minimum cumulative w up to a mark; R s<=X. Thus if s>H/2 (five) or s>X/2 (binary), R=1. Suppose kappa>0, hence M>=3 odd.
- If k=0, the previous small-residual sign and coverage theorem applies since U=eps b^j; five excludes negative, binary excludes negative since s>0. It forces N=n0 q^alpha, g=N/q and the last quotient prime, n0=n=4 or 1.
- If k!=0 and V<=b^g-1, (7) forces M prime and g=n: at least one group m>1 exists; a second divisor m>1 or a nontrivial S_1 would require another touched root. Consequently N=nq for an odd prime q. Since a single root touched, its positive mass must satisfy p>( (b^n-1)/V )^(q-1) in that group, or use the exact sharper p>=Phi_(2q)(b^n)/|C_q(U,y)|. This does NOT force the full quotient prime unless k=0.
- In all remaining cases with k!=0, V>b^g-1, giving (8).
For general s>0, R<=floor(H/s) or floor(X/s) respectively, so (8) holds as soon as the right hand side of (7) exceeds this floor. This constrains arbitrarily large residuals by the gcd of the actual cut depth and the exponent; it does not require the small residual threshold 501 or a fixed deficit s=H-O(1).

In five full forest, k!=0 displacements in the strong-envelope case with g>=8 satisfy
    5^d G < 2*5^(4-g) D,
so for single minus mark v, G=D_v/2, d=cumulative w, yields
    w_v < log_5 4 + 4-g
          + sum_(u outside subtree AND not strict ancestor) w_u
          + log_5 2 sum_(u outside subtree) h_u.
This follows by cancellation of strict ancestor own charge and the marked subtree mass just as in the prior singleton bound. The condition on g>=8 is only to ensure the simple coefficient bound; exact (8) works whenever the denominator positive. g is an odd multiple of 4, so the actual first g>4 is 12. This is a new large-g forced off-path charge/height cost.

## 5. Finer packets when n=n0
For full remaining source n=n0 (1 or 4), write u=N/n0, v=g/n0, B0=b^n0. Each group S_m for m>1 is composed of original packets Phi_(2l)(B0) with l|u and l/gcd(l,v)=m. In fact their product equals Phi_(2m)(B0^v) by the root-order characterization (or factorization over divisors of M), and the degree sum is exactly
    sum_(l|u, l/gcd(l,v)=m) phi(l)=v phi(m).
Proof at each prime q: with alpha=v_q(u), beta=v_q(v), if t=v_q(m)>0 then v_q(l)=beta+t and phi(q^(beta+t))=q^beta phi(q^t); if t=0, sum_(i=0..beta) phi(q^i)=q^beta. Multiply over primes. The same applies at m=1, omitting l=1 in the actual nonbase common group. If L_m is the set of original packets in that group which are wholly untouched, their product divides C_m(U,y) (or k for m=1). For m>1 and k!=0:
   sum_(l in L_m) phi(l) < phi(m) log_(B0-1)(V).
For m=1, k!=0:
   sum_(l in L_1, l>1) phi(l) <= log_(B0-1)|k|.
The first bound follows from strict lower size bound on packet polynomial values, including when L_m empty because V>=2. The second holds also when L_1 empty, |k|>=1. Thus even a single original packet with phi(l)>=phi(m) log_(B0-1)V (m>1) must be touched; multiple smaller packets can be treated together. This can sharpen (7) by demanding more than one touched original packet within a group.

## 6. Scope and provenance
No external advanced arithmetic theorem needed. Actual prime supply and inherited integer-envelope/lattice are the only nontrivial prior inputs; comparisons are exact. Regression checker tests homogeneous divisibility, group factorization, threshold and degree identities for finite algebraic controls, not actual UPN existence. No guarantee that every escaping solution has a cut with large g, a small R or bounded residual; dispersion, low gcd and large residuals remain genuine unresolved regimes. Thus no universal absolute X, a, e bound, no H2 closure, no Lean or official submission.
- Predecessor: https://github.com/miracleyacchi-lab/open-math-research/tree/0b373167943f04f5ea2d69639010dcfc8cdec029/Erdos1052/Reports/cyclotomic-shadow-cover-20261215
- Exact residual lattice: https://github.com/miracleyacchi-lab/open-math-research/tree/19a6cf9376d2bbafed5dedfe220351ce03a9de76/Erdos1052/Reports/quotient-residual-lattice-20261215
- Exact supply and transfer: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
