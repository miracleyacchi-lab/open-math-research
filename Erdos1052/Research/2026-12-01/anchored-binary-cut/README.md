# Erdős 1052 — nondegenerate binary signed cut and grouped valuation bound
2026-12-01. Status M (paper proof), C (exact regression controls), P (uncompiled Lean arithmetic candidates). Original H2 and R2 children remain open. No target, lease, submission or note change.

## Provenance and assumptions
Start ledger blob de4a62e07ca6dffc0adb5ddf8107cd00671411db (includes manual §18), index b8b8c9452c8505614e947e80d4aae9205983443b. Exact original H2 target at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40, target_H2.txt blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Integrated verification blob ee24362a12ed5cbbbe79c43cde056f109b5d0f9b; phase9 verification blob d7e84331fd984b7d8a7dbba8f046acd7cce6102a retrieved; previously reported 22/72 and 66/293 are not new declarations. Prior local `binary_signed_cut_20261201/README.md` left an apparent degeneracy when a even and w=0. This note resolves it, and improves the vertex-count estimate by grouping identical local valuations. The manual cyclotomic budget in §18 and the preceding Matveev source-count bound are not re-proved.

Let positive integers a,e and a finite set P of distinct primes excluding 2,5 satisfy exact balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p.

The standard complete unique-supplier ordinary-prime forest decomposition gives D2,D5. For p in D2 write h_p=v2(p+1)>=1, t_p=v5(p+1)>=0, M_p=2^h_p 5^t_p and p=M_p prod_children q -1. Write w=v5(2^a+1), X=w+sum_D2 t_p, Y=sum_D5 v2(p+1), N=|D2|. Use the established exact identities

    5^w prod_binary_roots p=2^a+1,
    sum_D2 h_p=a-Y,
    2^Y<5^X<2^(Y+1).

In particular X>=1 and Y>=2. All results below include empty D2 (then a=Y and the final grouped inequality is equality). No extra congruence, source-five cap, L/K bound, or transcendence input is needed.

## M1. The prime-3 anchor eliminates the exceptional cut
For integer threshold T>=1, replace M_p by zero at all vertices with h_p>=T, and recursively evaluate the signed forest; each cut vertex becomes -1. Write R_T for the product of resulting root values, A_T for the retained nodes visible from roots without crossing any cut. Induction gives all signed values odd and nonzero, congruent to the original values modulo 2^T. If a retained node has a child with absolute signed value >=3, the product of its children has absolute value >=3; since M_p>=2, its own signed value has absolute value >=5. This propagates to retained ancestors.

**Claim:** for all T>=3, 5^w R_T != 1.
- If w>0, the left side is a multiple of 5, even if signed or negative.
- If w=0 and a odd, 3 divides 2^a+1, so 3 is a binary root. It is an actual leaf with h=2, t=0; hence its signed value is exactly 3 for T>=3. Other root values are odd nonzero. Therefore |R_T|>=3.
- If w=0 and a even, each binary root r divides 2^a+1, so -1 is a square modulo r. By Fermat's little theorem r=1 mod4, hence h_r=1. The root product is 2^a+1=2 mod3; none of the roots equals 3, and at least one root r=2 mod3. Then 3 divides r+1; by complete ordinary supply 3 is a direct child of r. For T>=3 the root r and its child 3 are both retained. Thus |r_signed|>=5, and |R_T|>=5.

This establishes the claim for ALL exact balances and rules out the previously apparent exceptional multi-parent cut with first-cut h>Y+1. It does NOT assert R_2!=1; a degenerate threshold T=2 can exist, but T<=Y+1 automatically. The earlier depth-parity discussion is no longer needed for the exponent bound.

## M2. Visible cut gap and grouped inequality
For T<=a, the congruence implies 2^T divides 5^w R_T-1. A visible retained vertex obeys |value| <= (M_p+1) prod_child |value|, while a cut value has absolute value 1. Multiplying via induction on the visible subforest gives

    |R_T| <= prod_(p in A_T)(M_p+1)
             <= 2^(sum_A h+|A|)5^(sum_A t).

For 3<=T<=a, M1 and the exact transfer inequality give

    2^T <= |5^w R_T-1|
         <= 5^X 2^(sum_A h+|A|)+1
         <= 2^(Y+1+sum_A h+|A|).

The final step uses the integer bound 5^X<=2^(Y+1)-1. For T=1,2 the same resulting inequality T<=Y+1+sum_A h+|A| holds numerically. In particular every local h<=a-Y<=a, so this gives the bound at every valuation appearing in D2.

Let d_1<...<d_r be all distinct local h_p and m_j their positive multiplicities. Let S_j=sum_(i<=j)m_i d_i, K_j=sum_(i<=j)m_i, S_0=K_0=0. At T=d_j all visible retained nodes have h<d_j. Therefore

    d_j <= Y+1+S_(j-1)+K_(j-1).

Define B_j=S_j+K_j+Y+2. The preceding bound gives B_j<= (m_j+1)B_(j-1), by adding m_j(d_j+1) to B_(j-1). Since S_r=a-Y and K_r=N,

    a+N+2 <= (Y+2) prod_(j=1)^r(m_j+1) <= (Y+2)2^N.

The final comparison uses m+1<=2^m for nonnegative integer m. If r>=1, AM-GM also gives prod(m_j+1)<=(1+N/r)^r, hence

    N >= r[ ((a+2)/(Y+2))^(1/r)-1 ].

For fixed transfer X (hence fixed Y), this gives N>=log2(a)-O(1) without any analytic theorem. If additionally the number r of distinct local valuations is fixed, it gives N=Omega(a^(1/r)), a stronger conditional necessary growth rate. More generally X<=a^(1-delta) forces N>=delta log2(a)-O(1). None is an absolute bound on a; Y,N,r can grow. Earlier Matveev bound from N alone remains useful when transfer is unrestricted. The new theorem does not replace it in that regime.

## C. Exact computation
`python audit.py > verification.json` (standard library, two executions byte-identical). Trial division and full closure on binary sources 2^a+1, 1<=a<=32: 6 sources have unique ordinary supply; 59 cut thresholds checked; 5 source-only controls satisfy the necessary transfer relation (not all asserted actual unitary perfect numbers). Full balance controls (a,e)=(2,1),(6,1),(18,4), outside original e>=41. Empty D2 at (2,1) exposed an incorrect initial test precondition N>0; removed before final run, the theorem includes empty D2. 28,000 synthetic signed cuts with guaranteed root or direct-child anchor, recursive evaluation independently compared with full bottom-up computation. Synthetic labels need not be prime. 10,000 randomly generated admissible grouped recurrences, 9,825 strict improvements over 2^N. These are regression controls, not the proof of universality or a search of all H2 solutions.

## P. Lean and remaining work
Two arithmetic candidates in Erdos1052AnchoredBinaryCut.lean (signed_anchor_step, grouped_step); `lean` and `lake` unavailable in current runtime, no compilation or axiom report. The forest theorem and prime-3 anchor are paper proof, not Lean declarations. No increase in the audited declaration count. Original H2, R2 children, uniform bounds on X,N,r are open. Next target: use the grouped valuation distribution with the source cyclotomic constraints to constrain N or X uniformly; avoid merely adding finite congruence exclusions.
