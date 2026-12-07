# Linear binary-child-product bound in all H2 parity branches (2026-12-07 JST)

## Status and scope

Target is exactly saved blob b9ea54b770ec502f2dc5884bfa3e4178546b9985, Erdős #1052, Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. No statement or filters changed. The literal H2 remains OPEN. Start ledger blob 236cbd1757c596d69fead12acb2298926586a2d4; target reread; workflow and relevant earlier reports checked, not all historical proofs independently replayed. This is a mathematical paper proof using a prior mathematical dependency, not a Lean-certified proof.

Use exact balance (E):
(2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p,
where a,e>=1 and P is a set of distinct ordinary primes (excluding 2,5). All H2 conditions remain. An ordinary prime is supplied exactly once. Descendants are obtained by repeatedly factoring p+1. Write p+1=2^h 5^w J_p, where J_p is the product of its immediate ordinary children. For the true ordinary binary roots R_2, define M_2=prod_{p in R_2}J_p. The J_p are pairwise coprime, including when they are in distinct source packets. We do not assume a bound on M_2, X, e, the number of roots, depth or child sizes.

**Theorem:** Every H2 candidate satisfies a < M_2 < 2^a+1. In particular, the uniform bound on M_2 is equivalent to the remaining H2 bound on a. The new content is the quantitative linear inequality in ALL allowed binary parity branches; it is not a proof that M_2 is bounded.

Dependencies:
* Reports/completion-audit-20261207/GLOBAL_41_COROLLARY.md, blob 9b00d4ca1e86c4c9a71f7ea67e71c291bd06cc15, prior independently audited all-positive-E exclusion of 41. We use c=v5(2^a+1)<=1, which follows since a=10 mod20 forces source factor 41. That previous finite/analytic certificate is NOT newly independently re-executed here.
* Reports/binary-child-layers-20261203/README.md, blob 6f855b9900c3fdbc2d80c54bd5d71b32d1670368, prior signed transport and signed valuation arguments, earlier a<M2 for odd e and a<5M2 for signed a and both e parities. This report gives an all-binary-parity strengthening and removes the signed exceptional layer without a numerical bound on a.
* Previous packet-disjointness, exact transfer and order arguments are reused. No priority claim for all the underlying techniques.

## Preliminaries

Let b=2^v2(a), u=a/b. H2 excludes b=4, so b=1,2 or >=8. If a is odd, H2 excludes 3,5,7 dividing a.

For q^j|u, q odd prime, d=q^j and s=d/q, put x=2^(bs), Q=(x^q+1)/(x+1). This divides 2^a+1. Its ordinary roots have order exactly 2bd for base 2: the half-order divides bd with odd quotient, and a smaller q-adic order would also put p in 2^(bs)+1, contrary to ordinary multiplicity one. Thus p=1+2d*l for a positive integer l; for b=2 we will instead write p=1+4d*l. Distinct prime-power packets, and the base packet, use disjoint ordinary roots and disjoint child factors. Q>1 is a product of ordinary primes: for b=1 or b>=8 there are no source 5 factors, and for b=2 all 5 supply is already in the base 5 by c<=1 (which also excludes 5|u).

For even a, -1 is a square modulo every binary root, hence p=1 mod4 and h=1. For odd a, (2/p)=(-1/p) implies p=1 or 3 mod8, hence h=1 or 2. Also 3 is a binary true root for odd a, so every other ordinary prime is 1 mod3. In a nonbase packet this implies h+w odd. For q|a odd, (2^q+1)/3 is 1 mod3, being a product of ordinary roots other than 3; expanding 2=-1+3 modulo9 gives (2^q+1)/3=q mod3. Thus q=1 mod3, and by H2 filters q>=13.

The cases a=1,2 are not H2. In detail let X=c+sum_{D2}w, Y=sum_{D5}h, where D2,D5 are the entire disjoint binary and five forests. Cancellation gives T=5^X/2^Y=(1+2^-a)F(D2)>1 and 2/T=(1+5^-e)F(D5)>1, F(S)=prod_{p in S}(1+1/p). For a=1, X=0 impossible. For a=2, X=1 gives Y=2, so D5 contains at most two primes, F(D5)<=32/21. But e>=2 requires F(D5)>=8/(5*(1+5^-2))=20/13>32/21. Hence a>2 throughout.

## 1. Generic cancellation

For b=1 or b>=8 with q!=5, suppose all roots have positive w. If b=1, then x has order 4 modulo5, so q=3 mod4 would give Q=2 or3 mod5, impossible for a product of -1 residues. Thus q=1 mod4, Q=1 mod5. If b>=8, x=1 mod5 and Q=1 mod5 automatically. In both branches the number of roots is even and >=2. From
Q-1 = x*(x^(q-1)-1)/(x+1)
and LTE, v5(Q-1)=1+v5(q-1) (the exponent bs(q-1) is a multiple of 4, bs is a 5-unit, and x+1 is a 5-unit). The minimum w satisfies w<=1+v5(q-1).

Choose a minimum-w root and use 2^(h-1)*5^w*J=1+d*l. If w=1, J>d/10 for h<=2, and J>d/5 for h=1. If w>=2, set z=5^(w-1). Then q=1 mod z, d=1 mod z, l=-1 mod z. For h=1, l>=z-1 gives J>4d/25. For h=2, l is odd, so l>=2z-1 gives J>9d/50>d/10. In particular J>d/10 in either case. A w=0 root gives J>d if h=1, which holds for high binary dyadic valuation and also for nonbase odd-a packets by h+w odd.

## 2. Odd a: strengthen the first layer

Every q|a is >=13 and 1 mod3. In the first layer d=q, a w=0 root already gives J>q. Otherwise all w>0, q=1 mod4 as above. If minimum w is repeated by two roots, their h values are the same by h+w odd. Their distinct J values are congruent mod q, because the common factor 2^(h-1)*5^w is invertible. The larger J exceeds q.

If the minimum is unique, the first-order expansion of the even root product modulo 5^(w+1) gives w=v5(Q-1)=1+v5(q-1). Set z=5^(w-1). Now q=1 mod z but q!=1 mod5z. Write l=Tz-1 with T positive. Since p=1 mod3 and q=1 mod3, 3|l. In the h=1 case, p=1 mod8, so l=0 mod4, and w is even, z=-1 mod3. Thus T=5 mod12. In the h=2 case, p=3 mod8, so l=1 mod4, and w is odd, z=1 mod3. Thus T=10 mod12. In each case the minimum possible T (5 or10) would be divisible by5; that would force l=-1 mod5z, contradicting 5z|1+q*l and q!=1 mod5z. Hence T>=17 or22, respectively. Then l>2^(h-1)*5^w, giving J>q in both cases.

For each q^m||a select J_1>q, and J_j>q^j/10 from each higher layer (Section 1, or w=0). Disjointness gives
M2 > prod_{q^m||a} [q^(m(m+1)/2)/10^(m-1)] >= a.
Indeed q>=13 implies q^(m(m-1)/2)>=10^(m-1). This is a size-uniform bound on all odd prime powers, not a cutoff on prime values.

## 3. b>=8

Every binary root is a nonleaf. If J=1 then p=2*5^w-1, w>=1. The equality 2=5^(-w) mod p implies v2(ord_p(2))<=max(0,v2(p-1)-v2(w))=3 by v2(p-1)=3+v2(w). This contradicts v2(ord_p(2))=v2(a)+1>=4. The base 2^b+1 is 2 mod3, with no 5 factors, so some base root is 2 mod3 and supplies 3. All children in nonbase packets are therefore >=7.

The base is 2 mod5; not all roots can have w>0 (such a product is +/-1 mod5). Hence one base root has w=0, and b|J-1 with J>1, giving J>b.

In each nonbase prime-power layer, q=5 implies w=0 at all roots by their order. For any q, a w=0 root gives J>d; otherwise Section 1 supplies a root with J>4d/25 and another root has J'>=7. Their product exceeds d. Disjointness yields
M2 > b*prod_{q^m||u} q^(m(m+1)/2) >= a,
also for u=1.

## 4. b=2: signed layers and removal of final exceptional root

Here a=2u, u odd, c=1 and 5 does not divide u. The binary ordinary root product (4^u+1)/5 is 1 mod3. At most one root could be 2 mod3, because it supplies 3, and 3 itself is not a binary true root. Consequently every binary true root is 1 mod3.

Use signed N_r=2^r-chi(r)*2^((r+1)/2)+1 with chi(r)=(-1)^((r^2-1)/8). By prior signed transport N_s|N_{sq}; N_r is the five-free signed half. Since N_q is a product of roots 1 mod3, the signed mod3 table requires q=1 or3 mod8. In layer d=q^j, s=d/q, B=N_d/N_s>1 divides Q, and Q has v5(Q-1)=v5(q-1)=v. We have p=1+4d*l and
5^w J=1+2d*l.
If w=0 then J>2d.

If q=3 mod8, N_s and N_d alternate between residues 1 and3 mod5, so B is 2 or3 mod5. This forces w=0 for a root. Likewise if q=2 or3 mod5, Q=q mod5 forces w=0. For q=1 mod8 the previous signed identity gives B=1 mod5 and v5(B-1)=v+1. For clarity, s,d are 1 mod8; T=2^(s*(q-1)/2) is 1 mod5, and N_d-N_s=(T-1)(2^s(T+1)-2^((s+1)/2)). The second factor is 2 mod5, N_s is 1 mod5, and LTE gives v5(T-1)=1+v.

It remains to suppose all roots have w>0 and q=1 mod8 with q=1 or4 mod5.

**q=1 mod5:** Q=1 mod5, so root count is even. If the minimum w is repeated, distinct J for two roots are congruent mod2d, and larger J>2d. If unique, w=v>=1. Set z=5^v; d=1 mod z, so 2l=t*z-1 for a positive odd t. Since every root is 1 mod3 and q!=3, 3|l. If v is odd, z=-1 mod3 implies t=2 mod3, hence t>=5 and J=t*d-(d-1)/z>2d. If v is even, v>=2, the chosen root has J>24d/25. It is not in B: that would force v5(B-1)=v rather than v+1 by the unique-minimum expansion. All roots of B have w>=v+1 and B=1 mod5; since v5(B-1)=v+1, there exists a root there with w=v+1. Its same congruence gives J'>24d/125. Their product >576d^2/3125 exceeds 2d, since q=1 mod40 implies q>=41. These are distinct child products.

**q=4 mod5:** v=0, B has even root count (all w>0), and v5(B-1)=1 forces a root of B with w=1. Here 5J=1+2d*l and 3|l. If l>=6 then J>2d. The only remaining l=3 gives p=12d+1=5 mod8, J=(6d+1)/5>6d/5. But N_d/N_s=1 mod8: N_d=1 mod8, and N_s=1 mod8 also for s=1 (N_1=1). Every ordinary root is 1 mod4. Since the product B is 1 mod8, there must be another root p'=5 mod8 in B. This root cannot be a leaf: a leaf with h=1 has p'=2*5^w-1=1 mod8. Therefore J'>=3 and J*J'>18d/5>2d. This final mod8 argument removes the previously retained exceptional type, without restricting q to a finite interval or requiring odd e.

Thus in EVERY signed prime-power layer the product of immediate ordinary child factors exceeds 2d. Distinct layers have disjoint child factors. Since u>1 (a=2 was excluded),
M2 > 2^Omega(u)*prod_{q^m||u}q^(m(m+1)/2) >= 2u=a.

## 5. Converse and exact limitations

All allowed H2 branches have now been treated. There is at least one binary ordinary root (a>2 and c<=1). Let F(R2)=prod_{p in R2}(1+1/p)<=F(P)<2. Then
M2 = (2^a+1)*F(R2)/(5^c*2^(sum_R2 h)*5^(sum_R2 w)) < 2^a+1.
So bounding M2 absolutely would suffice, and follows from an absolute a bound. The new inequalities constrain actual child factors rather than only the number of prime factors of a or the sizes of true source roots. They do not give a uniform bound on those child factors, M2, X or a. No H2 solution or complete proof claimed. No Lean tools present; no formal check or submission attempted.

## 6. Arithmetic regressions

Local audit.py executed twice with identical verification.json. SHA256 of audit.py: 335f9be35a926dd98920dd114dda2acc483106a22a18ae858dc48f1394f0c4af. SHA256 of verification.json: 7cc35ead7dceadf370ac59f709d7e565a4ed3ec5a47fd64cf8d768cb7deaf3e0.
Counts: 9642 generic congruence profiles, 300 odd unique-minimum cases, 183 signed odd-minimum cases, 30 signed even-minimum pairs, 219 signed minus-one cases, 200 mod8 leaf checks, 16 signed-transport controls, 64 quotient-valuation/residue controls. Profiles are synthetic arithmetic tests, NOT asserted prime trees. Small ordinary-admissible binary sources with a<=32 recorded, and three actual exact E controls (a,e,M2)=(2,1,1),(6,1,7),(18,4,1463), none H2. The proof is all-size symbolic; tests do not prove the theorem. No actual H2 example or high-dyadic E example found in the regression.
