# The 7-height five-packet requires reserved small leaves: at most one/two minimal packets

2026-12-09 JST. M: all-size exact proof conditional on original actual E, `4|a`, and the inherited packet H=7 or H>=12 theorem; C: exact rational arithmetic regression. Original H2 remains OPEN, no new Lean or official checker.

## 1. Setup and genuine source reservations

Exact E: `(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)*5^e prod_P p`, with P distinct ordinary primes outside2,5. Assume `4|a`, e=2^s v with v odd. The binary source 2^a+1=2 mod3 forces the unique supplier of ordinary 3 into the binary forest. All vertices in the five-source forest are thus 1 mod3. Every vertex p has `p+1=2^h5^w prod(child)`, so `h+w` is odd. Every true five-source root has h=1, because its `5` order has 2-part 2^(s+1), hence it is 1 mod4. Unique ordinary supply makes the complete source packet forests pairwise disjoint.

For d|v,d>1 set Q_d=Phi_(2d)(5^(2^s)), D=2^s phi(d), H=sum_{p in C_d}v2(p+1), W=sum_{p in C_d}v5(p+1), V=|C_d|, f_d=Q_d/5^D. Prior verified paper bound for every nonbase packet is **H=7 OR H>=12**. In H=7 the exact rational signature (from `23/24<f_d<24/23`) forces W-D=-3, i.e. W=D-3, and F(C_d)= (128/125)/f_d. Since D is even, W is odd; summing h+w odd over vertices yields **V=H+W=0 mod2**. Every packet has a true source root of h=1.

The base five packet is 13 ->7 when s=1 (e=2v); it is 313 ->157 ->79 when s=2 (e=4v). Thus the leaf7 is unavailable to all nonbase packets in the first case, and leaf79 unavailable in the second case.

## 2. Sharp uniform lower abundance for H=7

Let b=2^s and use the exact Mobius identity

    f_d=prod_{t|d}(1+5^(-bt))^mu(d/t).

**For b=2.** If d is squarefree with even omega(d), then mu(d)=+1, and t=1 contributes `1+1/25=26/25`. Every other odd divisor t>=3, and

    sum_(t odd>=3) 25^(-t) <= sum_(t>=3)25^(-t)=1/15000.

Use `(1+x)^(-1)>=1-x` and `prod(1-x)>=1-sum x` to get

    f_d >= (26/25)*(14999/15000) >128/125.

This would give F(C_d)<1, impossible. Thus **no b=2 packet with H=7 has squarefree d and even omega(d)**, with no bound on omega(d).

For all other d, either `mu(d)=-1`, so the t=1 factor 25/26<1 and all later factors are bounded above by `15000/14999`, or `mu(d)=0`, so the first nontrivial factor has t=d/rad(d)>=3 and the same bound applies. Consequently

    f_d <=15000/14999,
    **F(C_d) >= T2 :=(128/125)*(14999/15000)=239984/234375.** (2.1)

**For b=4.** Sum ALL possible terms t>=1:

    sum_{t>=1}5^(-4t)=1/624.

Hence `f_d <=624/623`, irrespective of mu(d), and

    **F(C_d)>=T4:=(128/125)*(623/624).**           (2.2)

Both are exact rational bounds. The b=4 bound is weaker than T2 but exceeds the high-leaf path envelope below.

## 3. If leaves 7,19,79 are absent, height7 is impossible for either base

No packet C_d with H=7 can contain leaf31: it costs h=5, and there must be a different true root with h=1. Then V<=3; parity V even forces V=2, requiring that root to cost h=2 to reach H=7, contradicting h(root)=1. Leaf127 has h=7 and leaves no dyadic budget for a different root. Every genuine pure leaf 2^h-1 of h<=6 is 3,7 or31; 3 is reserved by the binary source and 7,31 are excluded in this section.

Every remaining genuine leaf has form ell=2^h 5^w-1, h<=6, w>=1, with h+w odd. The small candidate pairs are: (h,w)=(2,1) gives19, (4,1) gives79, (6,1) gives319=11*29 composite, (1,2) gives49, (3,2) gives199, (5,2) gives799=17*47. Excluding 19 and79, the only possible pairs are safely OVERCOUNTED by these six infinite progressions:

    (h,w)=(1,even >=4), (3,even >=2), (5,even >=4),
           (2,odd >=3), (4,odd >=3), (6,odd >=3).

For these pairs M=2^h5^w>=200, and the exact sum of 1/M over ALL such pairs is

    1/1200+1/192+1/19200+1/480+1/1920+1/7680
    =113/12800.                                      (3.1)

Partition every finite genuine forest into disjoint ascending leaf-started paths. A path starting from leaf ell has product <=(ell+1)/(ell-1)=1+2/(M-2), for any actual side branches. For M>=200, `2/(M-2)<=(200/99)/M`. Hence the sum of all path excesses is <=113/6336, and

    F(C_d)<=1/(1-113/6336)=6336/6223.              (3.2)

The exact integer comparisons yield

    6336/6223 < T4 < T2.

Therefore **every H=7 nonbase packet must contain at least one of the leaves 7,19,79**. No numerical cutoff on source exponents or packet size has entered this proof; the infinite leaf grid is bounded geometrically.

## 4. For b=2 the leaf79 alternative is impossible: 19 is forced

In the b=2 base source, the leaf7 is already supplied by 13. Suppose a nonbase packet has H=7 and no leaf19. Section 3 forces leaf79.

Leaf79 costs h=4. Parity V even and the obligatory true root h=1 imply that C_d has exactly FOUR vertices: 79 itself and three other vertices, each with h=1. Indeed V=2 would require the sole root to have h=3, V=3 is odd, and V>=5 would exceed the dyadic budget. All ordinary h=1 leaves other than79 must have even w>=4 (w=0 gives1; w=2 gives49), hence are >=1249. Every vertex not on the unique ancestor path from79 has a leaf descendant other than79, so is >=1249.

Let t in {1,2,3} be the number of h=1 ancestors of79. Along the ancestor path each new prime p satisfies p>=2q-1 for its child q. Write U(x)=(x+1)/x for the vertex abundance.

- t=1: the parent is >=157 and the two other h=1 vertices are >=1249, giving

      F(C_d)<= (80/79)(158/157)(1250/1249)^2 < T2.

- t=2: the first two parents are >=157,>=313 and the other vertex >=1249, giving

      F(C_d)<= (80/79)(158/157)(314/313)(1250/1249) < T2.

- t=3: no side vertices remain. All three rows are unary h=1 with w even. If the first multiplier uses w>=2, the parent labels are >=3949,>=7897,>=15793; if w1=0 but w2>=2, they are >=157,>=7849,>=15697. If the first two w are zero, the first parents are 157 and313, but the all-zero third parent would be `2*313-1=625`, NOT prime, so w3>=2 and its label is >=15649. Each of the THREE corresponding maximal products is strictly below T2:

      (80/79)(3950/3949)(7898/7897)(15794/15793) < T2;
      (80/79)(158/157)(7850/7849)(15698/15697) < T2;
      (80/79)(158/157)(314/313)(15650/15649) < T2.

All shapes contradict the exact lower bound (2.1). Thus

    **b=2 and H(C_d)=7  ==>  leaf19 belongs to C_d.** (4.1)

The number 19 can occur only once in P. Hence **there is at most ONE nonbase packet with H=7** across the ENTIRE five source for e=2v, independent of the number of packets and all five charges.

## 5. For b=4 only two seven-height packets are possible

The b=4 base already contains leaf79. By Section 3, each nonbase packet with H=7 must contain leaf7 or19, which are distinct ordinary primes. Their supplier uniqueness permits at most two distinct H=7 nonbase packets in the entire source:

    **b=4: #{d|v,d>1 : H(C_d)=7}<=2.**          (5.1)

This proof does NOT claim that either leaf is actually in a nonbase packet or that two such packets exist.

## 6. Stronger full-source budgets and low-height exceptional classifications

Assume literal high-dyadic H2 (`4|a`, e>=41, 8 not dividing e), hence s in{1,2} and odd v>1. Put k=tau(v)-1>=1.

Inherit the all-size packet height GAP `H(C_d)=7 or H(C_d)>=12` for every nonbase packet. The source base heights are H(C1)=4 for b=2 and6 for b=4. Sections4-5 then yield

    **e=2v: Y>=4+7k+5(k-1)=12k-1=12*tau(v)-13.** (6.1)
    **e=4v: Y>=6+7k+5 max(0,k-2).**             (6.2)

Since Y=floor(X log_2 5), the exact source balance implies X>=ceil(Y_min/log_2 5). No bound on X is inferred because it may itself grow.

If EVERY nonbase packet has H=7, then k<=1 for b=2, so tau(v)=2 and v=q is an odd prime; X=5, Y=11. For b=4, k<=2 and tau(v)<=3, so v=q or v=q^2 for an odd prime q. For k=1 X=6,Y=13; for k=2 X=9,Y=20. Inherit the previously proved full-source finite-X bound `e <= 5^X (X+floor(log_5(3X)))` (see shared ledger source bridge), producing

    **all-minimal b2: e=2q<=18750;**
    **all-minimal b4: e=4q<=109375, or e=4q^2<=11*5^9=21484375.**  (6.3)

These are quantitative bounds on the FIVE exponent e for a special family, not bounds on the binary exponent a. The general H2 with many packets of H>=12 remains open.

## 7. Arithmetic verification and provenance

`check_low_leaf.py` reproduces all displayed rational inequalities by exact integer Fraction arithmetic; it separately recomputes geometric sums, the small composite controls 49,319,799,625, and the base packet factors. It also verifies sample normalized Mobius values for squarefree even omega and nonsquarefree d. It is finite regression, not proof by inspecting finite exponents.

Main dependencies: `../five-packet-height-20261209/PROOF.md`, `HEIGHT_GAP.md`, `../source-leaf-mod8-charge-20261209/PROOF.md`, and the leaf-started path factor theorem in `../two-path-witness-20261205/PROOF.md`. Classical Subbarao–Warren (1966) https://doi.org/10.4153/CMB-1966-018-4; Graham (1989) https://www.fq.math.ca/Scanned/27-5/graham.pdf. The original open problem https://www.erdosproblems.com/1052 remains unsolved. No claim of literature priority, H2 closure, formal Lean compilation or official submission is made.
