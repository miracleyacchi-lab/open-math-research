# Erdős 1052 — multiplicity-weighted local level compression and gcd mass budgets

2026-12-04 JST. M: mathematical proof; C: finite exact regression checks; O: original H2 OPEN. No new uniform exponent bound or Lean kernel acceptance.

## 1. Exact domain and prior work

Use exact E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where P consists of distinct ordinary primes other than 2,5 and a,e>=1. The ordinary-prime valuation equations give unique incoming supply. Edges strictly decrease ordinary prime labels, so the ordinary descendants of the true roots from 2^a+1 and 5^e+1 form disjoint complete rooted trees D2,D5. Put h=v2(p+1),w=v5(p+1), c=v5(2^a+1), X=c+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h. Cancellation gives 2^Y<5^X<2^(Y+1), X>=1, Y>=2X. In particular the product F(T)=prod_(v in T)(1+1/p_v) for any collection of actual ordinary vertices is <2.

Original H2 is unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Exact saved type re-read, blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, at ../../Research/legacy/phase9/target_H2.txt. Its goal is a uniform absolute cap on a, not a relative cap. Start ledger d49f93738b6775614616d46b42aa44f7b84fb0ea (1889 lines); LEDGER_SOURCE, VERIFICATION, exact H2, prior root-local-compression (88db7f1880fd54eb226ae47c7362873f0e078f43), cumulative-charge-frontier, simultaneous-compression, entropy-packet, leaf-budget-root-mass, ancestral-gap and joint-budget entries consulted. This is a targeted continuity audit, not a line-by-line reproof of the entire archive. Public problem page https://www.erdosproblems.com/1052 and Formal Conjectures 1052.lean checked open; previous Subbarao–Warren/Graham literature context retained. No claim of priority over all literature.

Prior work already uses independent simultaneous approximations and a prime-value resultant argument. Those ingredients are inherited. The new step anchors at the maximum actual local valuation, treats repeated values once with multiplicity-weighted errors, and allows a balanced, signed source remainder. It yields a local mass inequality whose dimension depends on distinct values minus one, and a separate gcd inequality without any dimension bound.

## 2. Local theorem: arbitrary multiplicities and signed source remainder

Let beta be 2 or5, gamma=7-beta, kappa=3 for beta2,1 for beta5. Consider ONE complete actual ordinary-prime tree, with root p dividing beta^n+1 and vertex equations
p_v+1=beta^(b_v) gamma^(d_v) prod_child p_q,
where (b,d)=(h,w) on D2 or (w,h) on D5. Assume W=sum b_v satisfies 1<=W<=n and F(T)<2. Write N=#vertices, k=#vertices with b>0, m=max b, l=#distinct positive b-values, k'=#{v:0<b_v<m}, B=N+kappa sum d_v. Here B>=k>=1, m<=W<=km. Exact cancellation p F(T)=beta^W gamma^sum d gives log_beta p>W-1.

For the l-1 distinct smaller positive levels b_j let c_j be their multiplicities. If l=1 choose q=1. Otherwise choose EITHER uniform boxes Q_j=ceil(64 k' n/W) for every j, OR separate boxes Q_j=ceil(64(l-1)c_j n/W). In either case sum_j c_j/Q_j<=W/(64n). The mixed-precision denominators are not necessarily individually smaller than the uniform denominator; the two constructions are alternatives, not an entrywise comparison. By pigeonhole (partition the l-1 fractional coordinates into boxes of lengths 1/Q_j) there is 1<=q<=prod_j Q_j with integers j_v depending only on the level such that |q b_v/m-j_v|<1/Q_j on smaller levels. At b_v=m set j_v=q exactly; at b_v=0 set j_v=0. All j_v are nonnegative and <=q, since Q_j>=64. If needed take q=m with exact ratios whenever m<=prod Q_j, ensuring q<=m. The uniform option gives
q<=(ceil(64 k' n/W))^(l-1) (l>1); q=1 when l=1.
The mixed option gives the product of its own Q_j. Choose either available construction. There is no required bound on k,k',l.

Put u=floor(m/q)>=1, delta_v=b_v-j_v u, D=sum_v j_v (degree with all multiplicities). Then
D<=qW/m+W/(64n)<=2qW/m,                    (1)
sum |delta_v|<=D+mW/(64nq).                (2)
Indeed the anchor and zero level have zero rational approximation error, and the weighted sum of the other errors is at most W/(64n); replacing m/q by its integer floor costs at most j_v per vertex. Signed delta are essential.

**Claim**
m W <128 n q(B+2qW/m).                    (3)
In particular, at least one of
mW<256 n q B, or m^2<512 n q^2
holds. Since W<=km, also
**W^2<max(256 n k q B,512 n k^2 q^2).**    (4)

### Proof of (3)

For completeness rederive the polynomial mechanism. Define f_v(Z)=beta^delta_v gamma^d_v Z^j_v prod_child f_child(Z)-1. For every subtree let E_v=sum max(-delta,0), L_v=sum(1+|delta|+kappa d). Then P_v=beta^E_v f_v is integral: its recurrence is
P_v=beta^max(delta_v,0) gamma^d_v Z^j_v prod_child P_child-beta^E_v.
Its coefficient l1 norm is <=beta^L_v (induction, using gamma<=beta^kappa and beta>=2). At Z=beta^u, P_v evaluates to beta^E_v p_v. Every polynomial has positive leading coefficient because a constant subtree equals its positive actual value before denominator clearing. Every nonconstant f_v has a positive real root: when j_v>0 its value at zero is -1; when j_v=0 some nonconstant child has a positive root where the parent equals -1. In both cases it tends to positive infinity. The root degree D>=q>=1. Set L=B+sum|delta| and E=E_root, so E<=L.

Suppose contrary to (3) that mW>=128 n q(B+2qW/m). Then m/q>=128 and
L<=B+2qW/m+mW/(64nq)<=3m/(128q).
Consequently u>=m/(2q)>=L+3. By the elementary Cauchy bound all complex roots of P=P_root have modulus <=1+beta^L. Any nonconstant integer polynomial factor takes an absolute value >beta^E at beta^u, since each distance to a complex root exceeds beta^L. If two nonconstant factors existed, at least one of their nonzero integer values could have no factor p and hence absolute value <=beta^E, since P(beta^u)=beta^E p with p prime different from beta. Gauss's lemma implies P is irreducible over Q up to content.

Choose integer z nearest n/u, and put r=n-zu, |r|<=u/2. Then z>=1, z<=3nq/m. Define the integral polynomial
T(Z)=beta^max(r,0) Z^z + beta^max(-r,0).
It is positive on the positive real axis and at beta^u equals beta^max(-r,0)(beta^n+1), divisible by p. Thus Res(P,T) is a nonzero integer divisible by p, by irreducibility and the positive root of P. The Sylvester determinant and Hadamard bound give
log_beta p<=zL+D(|r|+1).
From the supposed threshold and (1),(2),
zL<=3W/128+3W/64=9W/128,
D u<= (qW/m+W/(64n))*m/q<=65W/64,
D<=2qW/m<=W/64.
Thus log_beta p<=19W/32<W-1, since W>=128. Contradiction. This proves (3) and hence (4). All inequalities concern the actual tree; no a priori cap on depth, degree, multiplicities, number of roots, n or transfer.

## 3. Global five-source cap in local distinct levels

For each charged true-root tree i in D5 let W_i=sum w>0, H_i=sum h, k_i=#positive vertices, l_i=#distinct positive values, k'_i=#positive vertices below its own largest positive value, B_i=N_i+H_i. Then k_i<=H_i, B_i<=2H_i, sum H_i<=Y, sum W_i=e-X. Define L0=max_i l_i and K'=sum_i k'_i. If there are no charged trees then e=X; otherwise L0>=1.

**e < [92 Y (256 max(1,K'))^(L0-1)]^2.** (5)

If e<2X then (5) is immediate from Y>=2X and M>=1. Otherwise sum W_i>=e/2. If K'>0, discard trees with k'_i>0 and W_i<=e k'_i/(4K'); their total W is <=e/4. If K'=0 discard none. On every remaining tree, the uniform box construction in section 2 gives q_i<=M=(256 max(1,K'))^(L0-1); for k'_i=0 it gives q_i=1. Applying (4) and B_i<=2H_i,k_i<=H_i,
W_i^2<529 e M^2 H_i^2,
so W_i<23 M H_i sqrt(e). The retained mass is >=e/4, yet <23 M Y sqrt(e), proving (5).

This is a polynomial relative cap for fixed L0, even if repeated positive values within every tree have arbitrary multiplicity and the set of levels differs from tree to tree. It improves the previous root-local cap in the large-local-count/small-local-level regime; it is not a stronger numerical bound in every regime. In particular L0-1<=K', so bounded K' implies e=O_(K')(X^2). No boundedness of K' or L0 is asserted.

An all-range concentration statement, not assuming L0 bounded: fix arbitrary integer l>=1, let M_l=(512 max(1,K'))^(l-1). If
e >= max(8X,(184 Y M_l)^2),               (6)
then the total W of trees with <=l distinct positive levels is <e/4 (or <=e/4 if the retained set is empty). Indeed the low-charge discard using e k'_i/(8K') costs <=e/8 and the rest of this collection has W<=23 M_l Y sqrt(e)<=e/8. In particular if e grows faster than every fixed power of X, a large fraction of its return charge must occur in trees with increasingly many distinct levels, rather than simply increasing multiplicities.

## 4. Exact local gcd inequality: independent of level count

For any actual tree of section 2 set g=gcd of positive b values, D=W/g. The same recursive polynomial construction can be used with u=g,j_v=b_v/g,delta_v=0 and no approximation. Thus E=0, coefficient l1 norm <=beta^B, positive real root, degree D. We claim

**g W < 8 n B.**                         (7)

If the opposite held then g>=8B>=8 because W<=n. Hence g>=B+3, so the prime-value argument above gives irreducibility. Set z nearest n/g and r=n-zg with |r|<=g/2. The same positive polynomial T gives a nonzero resultant divisible by p. Now z<=3n/(2g), and
log_beta p <= zB+D(|r|+1)
            <=3W/16+W/2+W/8
            =13W/16<W-1
since W>=g>=8. This contradicts cancellation. No bound on number of distinct levels, number of vertices, or root count enters (7).

For D5 define g_i as above and actual average normalized positive charge C_i=W_i/(k_i g_i)>=1. Equation (7) yields
g_i W_i<16 e H_i,
W_i^2<8 e B_i k_i C_i<=16 e H_i^2 C_i.
Therefore
**sum_i g_i W_i<16 e Y,**                 (8)
**sum_i W_i<4 sqrt(e) sum_i H_i sqrt(C_i)** (when positive-charge trees exist). If e>=2X, e/2<=sum W_i and
**e<64(sum_i H_i sqrt(C_i))^2<=64Y sum_i H_i C_i.** (9)
For any real C>=1, the charge in trees with C_i<=C is at most 4Y sqrt(C e). In particular, if all C_i<=C,
**e<64 C Y^2**, including the case e<2X using Y>=2X. This does not require a bound on level count: arbitrary many different levels are permitted when their average normalized size is small.

If all charged trees are internally single-level, C_i=1 regardless of multiplicity, so
**e<64 Y^2<346 X^2.**
The last numerical constant follows exactly from 2^93>5^40 and 64*93^2<346*40^2 (checked integer comparisons). The no-charge case e=X also satisfies this bound. More generally the same quadratic cap with factor C applies when every positive charge is at most C times its local gcd, without requiring such a pointwise bound when the average C_i condition suffices.

Combining (6) and (9), if e>=max(8X,(184Y M_l)^2,1024 C Y^2), then the total W of trees having BOTH more than l distinct positive levels AND C_i>C is at least e/2: the complement costs at most e/4+e/8, and X<=e/8. The inequality is strict if there is at least one nonempty charged tree with C_i<=C or at least one retained low-level tree in the estimates, but we only assert the safe weak bound >=e/2. This is a simultaneous concentration restriction on actual trees, not a proof that high-complexity trees cannot exist. From (8), trees with g_i>=G carry <=16eY/G of the total charge, giving an independent obstruction to large common divisors.

## 5. Binary companion and limits

On D2 use b=h,d=w,n=a, B_i=N_i+3 sum_tree w, B=sum B_i=N_2+3(X-c), K'_2=sum counts of positive h below the maximum of their own tree, L_2=max distinct h count in one tree. If D2 is empty, a=Y. Otherwise apply section 2 to all trees. If a>=2Y, their own-charge total a-Y>=a/2, so the same discard argument gives
a<[92 B (256 max(1,K'_2))^(L_2-1)]^2,
using k_i<=B_i instead of k_i<=H_i. If a<2Y no such estimate is needed. The local gcd inequality also applies: if every binary C_i<=C then for a>=2Y,
a<32 C B^2.
Both source estimates use the actual common transfer X. Neither controls X itself nor proves a uniform bound on B,L_2,K'_2 or the gcd-normalized averages. No implication that these numerical hypotheses necessarily hold. The unrestricted high-distinct-level branch remains open.

## 6. Verification and reproduction

Executed audit.mjs twice, exact JSON identical: 600 synthetic profiles; 454 repeated-level profiles; 608 local approximations/degrees/offset controls and balanced remainders; 3290 exact polynomial evaluations and norms each; 5000 abstract large-threshold checks; 20000 aggregate inequality checks; 8 small actual source closures/charged trees, 8 nonzero exact resultants, and 1 separately checked linear prime-divisor witness with negative balanced remainder (prior label 31249, not a new H2 solution). The main small-profile test had zero negative offsets; the additional test below explicitly covers signed offsets.

An initial secondary check incorrectly asserted every mixed-precision box denominator <= the uniform denominator. This is false; it was corrected by separating the two admissible constructions and using the actual product bound for each. Final weighted_audit.mjs executed twice, identical: 500 mixed-box and 500 uniform-secondary-box checks, 964 repeated anchors, 11 signed negative offsets, 1000 weighted-degree checks, 4000 exact rational large-threshold checks, 4000 gcd threshold checks, 8 small genuine local gcd controls, 10000 normalized gcd aggregate controls. The rational endpoint checks avoid underestimating L through rounding. The finite tests may overlap, and the synthetic trees need not have prime or distinct labels; no numerical controls are counted as universal proofs or new H2 solutions.

Files (read back before proof publication):
audit.mjs blob ec839ad9804bb70b33834cfbdb7c6a542a6ee827 commit 42e840504c9e2d41349a8e20d8597319d2dcb298.
verification.json blob 53096690ff7b9d1927bc93b6b031d0036040a5e4 commit 877dcfc04e9996c3b28ca16a89ce11500a351e5b.
weighted_audit.mjs blob e7ca80f1275596a34a57fa4bd5c49f9f9ed7280a commit 031e01624672c84a3acc49955af52554a413657b.
weighted_verification.json blob a201a5212911286f2a1154cb4131096bcc3d5c39 commit 261bb67b3e2919be619e5e9474ee390526167c87.

Reproduce from this directory:
node audit.mjs > /tmp/distinct-audit.json
cmp verification.json /tmp/distinct-audit.json
node weighted_audit.mjs > /tmp/weighted-audit.json
cmp weighted_verification.json /tmp/weighted-audit.json

Local command -v lean/lake/elan/leanchecker returned none. No new Lean kernel or axiom audit, official submission, assignment change or old-repository writes. Original H2/#1052 OPEN. New results prove relative caps for repeated-level and aligned-gcd regimes, and actual mass restrictions in escaping regimes. The remaining obligation is an absolute cap on a via the actual two-source/order restrictions; do not replace it by an assumed cap on transfer or complexity.
