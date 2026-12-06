# Pure odd quotients at the baseline m=1: complete-forest classification

2026-12-07 JST. Independent mathematical continuation. No external publication and no claim that arbitrary pure branched quotients, H2, or Erdős 1052 have been classified.

## 1. Definitions and precise conclusion

For integers m>=1 and odd t>=3, write

    Q_m(t)=(2^(mt)+1)/(2^m+1),  d=m(t-1).

A **pure-admissible quotient** means that Q_m(t) is an odd integer with v5(Q_m(t))=0 and has a finite complete ordinary forest C: its roots are the distinct prime factors of Q_m(t), all vertex labels are distinct primes outside {2,5}, each row is

    p+1=2^h_p prod_(children q) q,  h_p>=1,

and every ordinary label has exactly one supplier, either the quotient or a parent. In particular, repeated ordinary factors in a row, repeated source factors, and common descendants of different suppliers are forbidden. Put H=sum_C h_p and F(C)=prod_C(1+1/p). No exact two-source balance E is assumed; the quotient itself is the complete object under consideration.

**Theorem.** At m=1, the pure-admissible quotients are exactly

    t=3,5,7,
    Q_1(t)=3,11,43,
    C={3}, {3,11}, {3,11,43}, respectively.

If t=1 is permitted, the empty quotient Q_1(1)=1 is an additional trivial case. The assertion covers every odd t; there is no search cutoff in its hypotheses. Branching, root count, leaf count, and height are unrestricted in the theorem.

This extends the existing **pure-path** classification at m=1 to all complete forests. The surviving quotients happen to be paths, as a conclusion. All three nontrivial cases collide with the baseline source Q_0=3 when one asks for admissibility of the full source 2^t+1; this distinction is retained.

## 2. Prior results used, with their exact scopes

The following are prior results, not new assertions of this note.

1. [Pure-prefix cap, M1](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Research/2026-12-02/Recovered/pure_prefix_cap/README.md), blob `aa84276ba5dacbca801cf18a24fae43f4bd25230`, proves that every complete pure ordinary forest has

       F <= C_pure=1180591620717411303424/600933325557896522919 < 2.

   Although the report also studies actual E-prefixes, the M1 path decomposition and finite path bounds do not use E or an assumed F<2. They apply directly to the standalone complete forest defined above. The source was read in full here; its earlier computation of the path constants is inherited, not claimed to have been rerun.

2. [Pure-forest gap and exponent multiplicities, Section 2](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Research/2026-12-02/prime-power-budget/README.md) proves, for any such forest without 3,

       F <= U0=767725404160/576249850323 < 4/3.

   The local audited copy is `prime_escape_sources/PE14_prime_power_budget_README.md`, matching migrated blob `9f6110a09862b31975533745b576d314a53f7820`; the older original blob recorded in the ledger is `337e14192100397bb40bacfb9515b8969cf0e82c`. The direct proof was reread in full. Its leaf-path caps, needed below, are

       leaf 31: 256/243;
       leaf 127: 64/63;
       all other leaves with odd exponent h>=13: product <=3072/3071.

   The omitted possible exponents 9 and 11 give composite labels 511=7*73 and 2047=23*89. Dropping the factor for an absent leaf is valid; each remaining path cap is an individual upper bound. No additional bound on the number of leaves is used.

3. [Uniform binary quotient bounds, Section 2](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/uniform-binary-quotient-20261206/PROOF.md), blob `94b7a45d227d479b43f410e76abc18cd7b397041`, already classifies quotients whose entire closure is one pure path: (m,t)=(1,3),(1,5),(1,7),(2,3). Its single-path assumption is not silently extended to branching forests. This note supplies a separate proof for all forests at m=1.

## 3. Exact normalization for every pure quotient

Complete cancellation gives Q_m(t)F(C)=2^H. Since

    2^(d-1) < Q_m(t) < 2^d

and the prior bound gives 1<=F(C)<2, integrality of H forces H=d. Therefore

    F(C)=(1+2^(-m))/(1+2^(-mt)).                         (1)

For m=1 and odd t>=3, this yields

    4/3 <= F(C) < 3/2.                                (2)

The 3-free bound U0<4/3 forces the actual leaf 3 to occur. The actual leaf 7 is absent, because including both would give

    F(C) >= (4/3)(8/7)=32/21 > 3/2.

Each prime 2 mod3 supplies 3 through its successor. Hence at most one such ordinary vertex occurs, namely the parent of 3 if this parent exists. Every ordinary vertex outside 3 and that parent is 1 mod3.

Let P be the full unique ancestor path beginning at 3 and ending at its component root. Deleting all vertices of P leaves a complete, pure, 3-free forest. Its leaves are exactly the original leaves other than 3: no remaining vertex can have a child on P without violating uniqueness of parentage. This fact permits the prior 3-free leaf-path bounds to be applied to the remainder.

For any ascending path starting at q, its abundance is at most (q+1)/(q-1). Indeed successive labels obey q_next>=2q-1, and the geometric extremal path telescopes. Thus a known initial segment of P can be followed by this upper bound starting at a lower bound for the next parent.

Define

    V=(256/243)(64/63)(3072/3071).

Since 7 is absent, the remainder after deleting P has abundance at most V. We refine this when 31 or 127 is also absent.

## 4. Four cases for the path beginning at 3

### Case A: its first parent is neither 11 nor 23, or it has no parent

A parent of 3 is 2 mod3. Below 47 the possible prime labels are 5,11,17,23,29,41. The label 5 is forbidden, 17+1=2*3^2 repeats the ordinary factor 3, 29+1=2*3*5 has positive five charge, and 41+1=2*3*7 contains the already excluded leaf 7. Thus any first parent in this case is >=47.

Consequently

    F(P) <= (4/3)(48/46)=32/23.

The no-parent case F(P)=4/3 obeys the same inequality. Therefore

    F(C) <= A=(32/23)V
               =536870912/360440199.

### Case B: its first parent is 23

The initial path contributes (4/3)(24/23)=32/23. If a further parent exists and is unary, its dyadic exponent is even: the child 23 is 2 mod3 while this parent and every side child are 1 mod3. The smallest exponent h=2 gives 91=7*13, which is composite. Thus a unary continuation has label >=2^4*23-1=367.

At a branching continuation, every side child's complete subtree is disjoint from P and has no leaves 3 or 7. Its smallest possible leaf is 31, so the side child is >=31. The branching parent is therefore >=2*23*31-1=1425, also >=367. If the path stops at 23, the following bound remains valid.

    F(P) <= (32/23)(368/366),
    F(C) <= B0=(32/23)(368/366)V
                =4294967296/2867850279.

### Case C: its first parent is 11, but the next parent is not 43 or is absent

The initial path has product 16/11. The leaf 31 is impossible, because

    (16/11)(32/31)=512/341 > 3/2.

A unary parent of 11 has even dyadic exponent by the same mod3 argument as in Case B. The exponent 2 gives 43, excluded in this case. The next possible exponent gives a label at least 2^4*11-1=175. A branching parent has a side child >=31, already enough to give 2*11*31-1=681>175; the absence of 31 only makes this lower bound weaker and safe.

    F(P) <= (16/11)(176/174)=128/87.

The remaining leaves are 127 and leaves of exponent >=13. Hence

    F(C) <= C0=(128/87)(64/63)(3072/3071)
                =8388608/5610717.

### Case D: the path begins 3,11,43

The initial product is 64/43. The leaf 31 is already absent as in Case C. The leaf 127 is also absent, since

    (64/43)(128/127)=8192/5461 > 3/2.

Every side child now has a complete subtree with a leaf at least 8191. Any branching continuation above 43 therefore has label at least 2*43*8191-1>5503.

A unary continuation has odd dyadic exponent: the child 43, the new parent, and every possible side child are 1 mod3. The first three possibilities are composite,

    2*43-1=85=5*17,
    8*43-1=343=7^3,
    32*43-1=1375=5^3*11.

Thus a unary continuation has label at least 2^7*43-1=5503. Again a terminating path satisfies the same upper bound. Only leaves of exponent >=13 remain outside P, so

    F(C) <= D0=(64/43)(5504/5502)(3072/3071)
                =4194304/2816107.

## 5. Uniform exclusion of every odd t>=11

The four rational bounds satisfy, by integer cross multiplication,

    max(A,B0,C0,D0)=B0
       =4294967296/2867850279
       <1024/683.

But (1) is strictly increasing as t increases, and at t=11 its value is exactly 1024/683. Therefore every odd t>=11 is impossible. This is an all-size inequality, not a conclusion from checking t only up to a finite bound.

The remaining odd t>=3 are 3,5,7,9. At t=9 the quotient is 171=3^2*19, which is inadmissible because of its repeated source factor 3. The other three quotients have the complete pure closures

    3+1=4;
    11+1=4*3;
    43+1=4*11.

They give exactly the three claimed forests. This proves the theorem.

## 6. General-baseline boundary and verification scope

Equation (1) holds for all m>=1 by the inherited pure-forest bound. The familiar odd-m leaf-tail obstruction excludes m>=3 odd; the earlier signed-quotient obstruction excludes m>=6 with m=2 mod4. Those are applications of prior pure-quotient arguments, not new general classifications here. The m=2 branch is handled separately using signed halves and the archived no-unary-uncharged-half theorem; the independent literature reviewer confirmed that t=3 is the only nontrivial case. It is not a new classification claimed here. Arbitrary branched pure quotients with 4 dividing m are not all excluded by the proof above; Section 7 gives a unique-candidate restriction rather than a complete existence classification.

The companion `baseline_check.py` performs exact rational checks of every displayed constant, the residue and small-label exclusions used in the four cases, and small complete-source-closure controls. These checks do not replace the universally quantified path arguments. This note did not rerun the inherited pure-prefix computation; the integrated main audit separately recomputed its five small leaf-envelope constants, as recorded in PROOF.md. No Lean kernel execution, full H2 proof, or absolute H2 exponent cap is claimed.

## 7. Independent audit of the general-baseline pure-successor bound

The root agent's general theorem is valid. It localizes the previously proved [divisibility-transfer M2](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/divisibility-transfer-20261205/PROOF.md), checked blob `086c50b83580abb15868becfe28c2796e5f5ca38`, to a standalone pure-admissible quotient and supplies the small-baseline cases. The predecessor report concerns two exact E solutions and k=v2(m)>=3; its packet and no-consecutive-layer mechanisms are prior work. Their local use below requires no admissibility of the denominator source, no E completion, and also treats k=2.

**Local conclusion.** For every fixed m>=2, there is at most one odd t>=3 for which Q_m(t) is pure-admissible. At m=2 it is t=3. If m>=3 and such a t exists, then necessarily

    m=2^k q^j,  k>=2, j>=1, q an odd prime >=5,
    t=q.

Thus the sole candidate is determined by the odd part of m, and

    mt=mq <= m^2/2^k <= m^2/4.

This is a necessary bound on a pure extension of a fixed baseline, not an absolute cap on arbitrary source exponents. Existence or nonexistence of all remaining candidates is not settled here.

### 7.1 Low dyadic branches and m=2

For odd m>=3, the leaves have distinct odd exponents h>=m+2. Their path weights sum to at most (2/3)2^(-m), contradicting (1) for every t>=3. This is the prior odd-leaf-tail argument.

For m=2s with s>=3 odd, the prior signed-quotient proof in divisibility-transfer M1 applies verbatim to the standalone quotient. Each of the two signed quotients is an integer factor of Q_m(t), with a disjoint pure closure. The quotient normalized over the minus denominator is >1; the other normalized quotient is >1/2. After multiplication by the individual abundances both are dyadic powers, respectively >=2 and >=1. Their product must be 1 by H=m(t-1), a contradiction. The signed divisibility uses only that t is odd, not prime.

At m=2, the case t=5 has a quotient divisible by 5. For t>=7, zero direct five charge implies v5(2^(2t)+1)=1. Split the two signed halves into the half without 5 and the other half divided by 5. An uncharged plus half would cost at least t+1 own-2 units while the other half costs at least t-2, since A_t^-/5>2^(t-3). This contradicts total H=2t-2. Thus the uncharged half is the minus half. Its size lies strictly between 2^(t-1) and 2^t, and its abundance lies in [1,2), so its own-2 cost is H=t. Each of its leaves has dyadic exponent >=(t+1)/2. It therefore has exactly one leaf and one unary component. The prior [UnaryArithmetic.no_unary_uncharged_half](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Lean/legacy/phase9-378456c/UnaryArithmetic.lean), parameter (t-1)/2>=3, excludes it. Its archived statement and proof were independently reread; no new Lean run is claimed. The case t=3 is the actual pure closure 13->7.

For the connection to the older e=1 classification: (1) gives F<5/4, so 3 is absent from C. Adjoining the separate leaf 3 produces exact E with a=2t,e=1, because Q_2(t)F=2^(2t-2), 2^(2t)+1=5Q_2(t), and 3+1=4. Thus the earlier squarefree-odd-part unitary-perfect classification applies directly. This bridge is special to m=2; it is not assumed in the m=1 theorem. The literature audit identifies the m=2 classification as a direct corollary of Graham (1989), so the elementary argument here is a reproof.

### 7.2 Positive-sign packets force one prime axis

Now let m=b u, b=2^k>=4, u odd. The quotient factors exactly as

    Q_m(t)=prod_(d|ut, d not dividing u) Phi_(2bd)(2).

Each factor has a disjoint pure complete forest, since the entire quotient is admissible. For a packet with even radical size, the prior cyclotomic envelope gives

    1<R_d=Phi_(2bd)(2)/2^(b phi(d)) <=1+2^(-b d/rad(d)).

Dyadic cancellation and F_d>=1 then force

    F_d >= 2/R_d >= 2/(1+2^(-b)) >=32/17.

But every factor forest has F_d<=F(C)<1+2^(-m)<=17/16. Such a packet is impossible.

Choose any prime q whose multiplicity grows from u to ut. If any other prime r divides ut, then

    d=q^(v_q(u)+1) r

divides ut, does not divide u, and has radical size two, a contradiction. Hence u=q^j and t=q^ell for one odd prime q, allowing j=0 at this stage.

### 7.3 The denominator baseline cannot be a pure power of two

If j=0, the first new packet is (2^(bq)+1)/(2^b+1). For b>=8, the inherited pure negative-packet argument forces the Mersenne leaf 2^(b+1)-1 and its unary parent 2^(b+2)-3. If k is odd, b=2 mod3 makes b+1 composite. If k is even, b is 1 or 4 mod5: the latter makes b+1 composite; in the former case b=6 mod10 and the proposed parent is a multiple of 11 greater than 11. Thus no b>=8 works.

For b=4 all labels exceed 16 by (1), so leaves 3 and 7 are absent. The stronger individual caps in the prior pure-prefix report give

    F(C) <= (8192/7791)(8192/8127)(4096/4095)(49152/49151)
          =4503599627370496/4248038789094555
          <256/241.

However (1) at m=4, t>=3 is at least 256/241. Their exact difference is

    256/241 - 4503599627370496/4248038789094555
      =2130419811916544/1023777348171787755 >0.

Thus j>=1 for every remaining candidate.

### 7.4 Only one new layer can remain

The case q=3 has a pure tripling packet. At any baseline M>=3 its own-2 total is 2M and every leaf exponent exceeds M, so it has exactly one leaf and is a unary path. The old pure-path classification excludes this. Therefore q>=5.

For each new layer the baseline is M=b q^i, with i=j,...,j+ell-1. These M are >=20. The inherited mandatory-leaf/parent argument excludes each of the residue classes

    M=2 mod3, M=4 mod5, M=6 mod10.

If k is odd and q!=3, every even i gives M=2 mod3. If k is even and q!=5, every even i gives M=1 or4 mod5, hence one of the last two forbidden classes. If k is even and q=5, every odd i gives M=2 mod3. Any two consecutive indices therefore contain a forbidden layer. Consequently ell=1, as claimed.

The sharper inherited filters are also valid: k odd requires j odd and q=2 mod3; k even with q!=5 requires j odd and q=2 or3 mod5; k even with q=5 requires j even. These are necessary filters, not existence assertions.

## 8. Executed independent finite checks

The standard-library verifier completed successfully. It checks four m=1 rational case bounds, three forbidden-leaf products, the required small-label exclusions and mod3 parity, and the b=4 envelope. Complete trial division covers 46 quotient inputs with 1<=m<=12 and mt<=36: ten are ordinarily admissible, and four are pure, exactly the three m=1 examples and m=2,t=3. These are nonempty controls; absence of m>=3 pure examples in this box is explicitly not a general nonexistence result.

The general local reduction was also checked on 2,474 constructed new even-radical divisor witnesses, 76 single-prime-axis controls, and 3,300 consecutive-layer residue controls. These are algebraic regressions; they do not assume that the tested residue patterns arise from actual prime forests. The old large pure-prefix certificate and its Lean environment were not rerun.
