# Local parity-gap bounds for five-source quotients and cyclotomic packets

2026-12-12 JST. M/C/O: paper deductions and executed exact finite regressions, no official node closed. Starting shared ledger 1fcb7f698ae7d2cbba1782bcf3420c2ce7ef19b7; previous transfer-weighted-joint-frontier proof 8f53e5eeae0d372d6837df924569a6b83cdff008, local-packet-complexity-20261211, ancestor-charge-gap/constant-loss-charge-rank, signed-binary-runs-20261208 and antichain-scale-rank reviewed. Credit the earlier forest antichain expansion and whole-five-source bound e<=4(1+Y)A(D5) (signed-binary-runs); the global polynomial-in-Y consequence alone is not a new result. New deductions are the local quotient parity separation, fixed-cofactor prime-power axis bound, primitive packet repeated-part bound, support compression by minimal positive OWN-charge vertices, and disjoint local resource allocation. Neither a uniform leaf bound nor a uniform exception bound at fixed leaves is established. Both e parities and sibling 8|e retained. Public Left to Solve root read as open https://lefttosolve.com/p/Erdos1052.erdos_1052 ; deep assigned H2 page and erdosproblems.com direct fetch unavailable. Prior exact R2 source f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 retained; not a complete current tree/notes/lease or archive-wide priority audit.

## 1. Exact forest and support bounds

Use E=(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p, ordinary distinct primes outside 2,5. Unique ordinary supply yields disjoint complete descending trees. In any nonempty complete ordinary forest T, with rows p+1=2^h_p 5^w_p prod child, put H=sum h_p, W=sum w_p, L=number of leaves, r=number of vertices, Pplus=#vertices with w_p>0. Thus 1<=L<=r<=H. Define polynomial f_p(z)=2^h_p z^w_p prod_child f_q(z)-1 recursively and G(z)=prod_root f_p(z). Evaluation G(5) equals the product of true labels. G(z)=1 mod2 in F2[z], since all h>=1.

For an antichain I of T (including empty), let T_v be complete descendant subtree of v, H_v,W_v its charges. Expansion by cutting complete subtrees gives exactly
 G(z)=sum_I (-1)^|I| 2^(H-sum_I H_v) z^(W-sum_I W_v).
Induct on the root recursion: either select the root (cut all its subtree), or select independent antichains of children and multiply by the root multiplier. Let D=number of nonzero coefficients after collecting like exponents. D>=1 since G mod2=1. Choose one child per internal vertex to partition into L disjoint ascending leaf-started paths with lengths r_i, sum r_i=r. Every antichain chooses at most one vertex per path; hence
 D<=A(T)<=prod_i(1+r_i)<=(1+H/L)^L.
At the j-th vertex from bottom of each path, H_v>=j. Consequently
 ||G||_1 <= 2^H sum_I prod_(v in I)2^-H_v
 <= 2^H prod_i(1+sum_(v in path_i)2^-H_v) <= 2^(H+L).
The earlier full-source signed-digit estimate used the unweighted antichain count. Here the coefficient norm is bounded without an extra log A loss.

NEW compression of exponent support: D<=2^Pplus since the omitted union of subtrees determines a subset of positive-own-charge vertices. If Pplus=0 then D=1. Otherwise let B be the number of positive-own-charge vertices with no positive proper descendant. The distinct nonempty sets S_v={positive vertices in T_v} form a laminar inclusion forest. Its minimal sets are singletons of precisely those B vertices, so 1<=B<=L. For every distinct S choose its lowest original vertex representative (all reps for a given nonempty set lie on a single chain). If representative is positive, charge to that vertex (at most Pplus); if zero-own-charge, it has >=2 nonempty child sets, both strict subsets, hence the set-node is branching in the laminar forest. The latter count is <=B-1. Thus #distinct nonempty sets<=Pplus+B-1. Each original antichain maps after deleting empty sets to an antichain in this inclusion forest, and its omitted W is determined by that selection. Partition inclusion forest into B leaf-starting paths, apply AM-GM:
 D <= (1+(Pplus+B-1)/B)^B <= (2+Pplus/B)^B.
In particular B=1 yields D<=Pplus+1, even with unbounded total L and many w=0 branches. B counts terminal positive OWN charge, not the official number of leaves or cross-charge width.

## 2. Parity-gap lemma

Let F(z) be a nonzero integer polynomial with F(5)=0. Choose integer J with 5^J>||F||_1. Split its ordered nonzero exponent support at every gap >=J. Every block evaluates separately to zero at 5: at any such cut after exponent k, low sum is divisible by 5^k_next and has absolute value <=5^k ||F||_1 < 5^k_next. Therefore every block contains an even number of odd coefficients, since 5 is odd. If an odd coefficient at exponent N has no other odd coefficient within distance G, then its block must span at least G, hence G < (number of nonzero terms-1) J. This elementary integer argument is a new use of parity to localize the source exponents, not an application of a conjectural transcendence estimate.

## 3. Local odd quotient theorem (new)

Let n|e,e/n odd, m|n,n/m odd>=3, and Q=(5^n+1)/(5^m+1). Q is an odd integer>1 coprime5, all its prime factors ordinary and squarefree in E. Their complete forest is disjoint from all other source root forests, so use H,L,D,Pplus,B intrinsically in THIS quotient, no global charge premise. Then G(5)=Q and
 F(z)=z^n+1-(z^m+1)G(z)
 has F(5)=0, F mod2=z^n+z^m, exactly two odd coefficients. Norm <=2+2^(H+L+1)<5^(H+L) since H+L>=2 (check base2 and induction). J=H+L suffices. Support size<=2D+2. The parity lemma forces n,m in the same block, hence
 n-m < (2D+1)(H+L), n < 9 H D.
In particular
 **n < 9H(1+H/L)^L.**
Also n<9H*2^Pplus and, if Pplus>0, n<9H(2+Pplus/B)^B. At bounded B this gives n=O_B(H^(B+1)) even without a total leaf cap. At B=1, n<9H(Pplus+1)<=9H(H+1). For local L fixed and H=o(n), Pplus grows at least as a fixed power of n/H: n<9H(1+2Pplus)^L, so local K>=Pplus-L >( (n/(9H))^(1/L)-1 )/2-L. This is a lower bound on internal exceptions in escape regimes, not the desired general upper bound.

For a whole odd-multiplier subsource 5^n+1=2 G(5) (n|e,e/n odd) the same proof uses F=z^n+1-2G, odd exponents 0,n, and <=D+2 terms, giving n<4H D. This recovers/improves constants of the earlier global digit estimate; new positive-charge support compression gives bounded-B polynomial dependence.

## 4. Fixed cofactor and primitive packet scale (new)

Let e=b*u, b dyadic,u odd, q^j|u and c|u/q^v_q(u). Set N=b q^j, P_c(z)=Phi_(2c)(z), k_c=#nonzero coefficients, M_c=||P_c||_1, D=local support size as above. The genuine primitive packet
 Phi_(2cq^j)(5^b)=P_c(5^N)/P_c(5^(N/q))
 is ordinary squarefree and its own complete forest gives G(5) equal to this quotient. Let F=P_c(z^N)-P_c(z^(N/q))G(z). Mod2, F reduces to the difference of the two P_c polynomials. P_c is monic, deg phi(c)>=1, so odd coefficient at N phi(c) is separated from all other odd exponents by >=2N/3: other numerator exponents <=(phi(c)-1)N, denominator exponents <=phi(c)N/q. With J_c=1+floor(log_5(M_c(1+2^(H+L)))), norm criterion and support<=k_c(D+1) imply
 **N < (3/2)(k_c(D+1)-1)J_c.**
For fixed c and L, N=O_(c,L)(H^(L+1)), effective; independent of other packets, no assumed bound on q or j or b. With B fixed the same polynomial bound replaces L by B even if total leaves grow. This strengthens local logarithmic charge-vs-index estimates in fixed-cofactor, bounded-width families, not a bound on arbitrary moving c.

For arbitrary d>1|u, s=omega(d), m=b d/rad(d), Mobius product writes Q_d=Phi_(2d)(5^b)=P_+(5)/P_-(5), where P_plus/minus(z) are products of 1+z^(b f) over divisors f|d with mu(d/f)=+1/-1. Each polynomial has coefficient norm C_s=2^(2^(s-1)) and exponents multiples m. Highest exponent of P_+ exceeds highest exponent of P_- by b phi(d)>=m, and P_+ is monic. F=P_+-P_- G reduces mod2 to P_+-P_-, hence top odd exponent is at least m away from any other odd exponent. With J_s=1+floor(log_5(C_s(1+2^(H+L)))), support<=C_s(D+1), get
 **b d/rad(d) < (C_s(D+1)-1)J_s.**
For fixed radical rank s and local L (or B), the dyadic-times-repeat scale is polynomial in the local two-charge. This covers arbitrary moving exponent primes, but does not bound the whole index bd by this estimate alone.

## 5. Disjoint local budgets

For global five forest let Y=sum h=floor(X log_2 5), L5=#leaves. Every primitive packet d|u contains at least one ordinary prime: base Q1=5^b+1 has v2=1 and odd part>1; other Q_d are odd>1 and coprime5, from cyclotomic factorization (or product over unit-circle roots). Thus tau(u)<=L5. For q|u, the top odd quotient (5^e+1)/(5^(e/q)+1) has local leaf count L_Q<=L5-tau(u/q), local H_Q<=Y. Section3 implies
 e<9Y(1+Y)^(L5-tau(u/q)).
In particular, fixed L5 with u>1 yields polynomial exponent at least one smaller than the old whole-source antichain estimate.

More localized: for each q^j|u (j>=1), use Q=(5^(bq^j)+1)/(5^(bq^(j-1))+1), one primitive prime-power layer. All such packets disjoint. Let H_qj,L_qj be its local charges/leaves. From n<9H(1+H)^L <=9(2H)^(L+1) we get n^(1/(L+1))<6H, so
 **sum_(q^j|u,j>=1) (b q^j)^(1/(L_qj+1)) < 6Y.**
For r=omega(u)>=1 choose maximal power q^v_q(u) for each q. Their leaves sum to <=L5-(tau(u)-r), since all other primitive packets spend at least one. Multiply the local bounds using b^r prod q^v_q(u)>=e:
 e<9^r Y^r (1+Y)^(L5-tau(u)+r)
 <=9^r(1+Y)^(L5-tau(u)+2r).
This can improve the top-quotient exponent for several distinct exponent primes. At fixed L5 and tau(u)=L5 (each packet one leaf) the exponent is only 2r. All constants explicit, no bound on Y or global leaves. For u=1 use whole-source version, e<4YD. This is genuinely a local quantitative constraint, not a full solution of R2.H2.

## 6. General odd-source algebraic extension

The parity argument needs an odd evaluation base beta, even row coefficients m_p=b_p beta^w_p with b_p positive even, and a complete forest decomposition of the actual quotient. It applies to arbitrary moving other repeated bases: put B0=log_2(C prod b_p), where C odd is direct other-hub factor for an odd quotient; G(5) replaced by G(beta) and Q=C G(beta). Norm of CG<=2^(B0+L), CG mod2=1. Choose J=1+floor(log_beta(2+2^(B0+L+1))). Then n-m<(2D+1)J, n<(3/2)(2D+1)J. No fixed other-hub count or alphabet. For a full source with even C use F=z^n+1-CG. An actual complete ordinary or unsplit-prime-power decomposition is required; no assertion every repeated hub has this form. This is not a solution of general UPN finiteness.

## 7. Verification and limitations

Local check.py actually executed twice with byte-identical output. 1208 forest profiles and path partitions, 608 exhaustive antichain replays (24292 indexed antichains), 900 synthetic exact zero-sum gap profiles, 2833 verified zero blocks, 3 local whole-source controls, 2 local odd quotients, 3 primitive packet controls including d=15 with moving-axis formulas, 4 prime-axis controls, 2000 packet allocation profiles, one exact known complete E (a18,e4, outside literal H2). Local source closures for n3,6,15 need not extend to full UPN; explicitly not asserted to do so. Synthetic forests are not claimed primes. Tests verify arithmetic only; mathematical proof above is separate. Local check.py SHA256 bc90f4066e590802e3bbeb227f79364150e2ad51d9b5b2ff78902d2883d294c1, check.log SHA256 1da7eda509a58689f1bd3a4f7e2c1a8b39d6e13a700f18b668c151c89bbdc24f. Lean/lake not installed here; no kernel/axiom/official checker/submission. Local actual storage guard requires Git checkout; not run; compact new report, no existing ledger overwrite or active imports. Neither R2 child nor H2 nor original #1052 proved. No progress percentage.
