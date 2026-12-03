# F-041-global — A smaller common packing for optimal joint growth

Date: 2026-12-02 JST. M (mathematical proof) + C (exact finite regression), Lean P (not verified). The original Friedland conjecture remains unresolved. This is an extension of F-040, using the h=0,1 base theorem of F-038. No claim of literature priority.

## 1. Definitions and theorem

Over C, a marked tangent problem in A x B x n consists of R factor triples (x_t,y_t,z_t), the first m with nonzero third factors and the others with zero third factors (dummies). The actual tangent is the sum of the three derivative spaces at all R triples, i.e. the image of (u,v,w) -> sum_t(u_t tensor y_t tensor z_t + x_t tensor v_t tensor z_t + x_t tensor y_t tensor w_t). Full means all A*B*n coordinates are spanned. In the construction, the first m third factors are nonzero; existence of full witnesses is a polynomial rank-open condition.

**Theorem 1.** Suppose the marked tangent in A x B x n at R0 terms is full for some factors. Assume n>=2, m>=0, R0>=m, and d=min(A,B)*n-m>=n. Write d=kn+s, 0<=s<n. If s=0, or if s>0 and k+n/gcd(n,s)<=min(A,B), then for all P,Q>=0 the marked tangent in (A+P) x (B+Q) x n is full at

    R0 + P*Q + ceil((Q*(An-m)+P*(Bn-m))/n).

The mark count is unchanged. The result is existential; it does NOT assert extension of every fixed choice of marked factors. The new condition replaces F040's k-1+(n+s)/gcd(n,s)<=min(A,B). It is strictly weaker if s/gcd(n,s)>1. For s>0 the condition is equivalently ceil(m/n)>=n/gcd(n,m). In particular m>=n(n-1)+1 always suffices for this budget, provided d>=n.

## 2. The new packing lemma

Assume A<=B by exchanging the first two axes. Set d_A=An-m, d_B=Bn-m. If s=0 choose k weights n and zeros up to A rows, and append B-A full weights n for the B-axis. The strips pack into full groups directly. Now let s>0, g=gcd(n,s), K=n/g, j=s/g (1<=j<K). The A-list consists of k-1 full weights n, ONE heavy weight s, K small weights g, and zeros. Its positive length is k+K, its total is d_A. Append B-A weights n to get the B-list. Both sides have the same heavy and small items.

For any nonnegative integer L, we construct ceil(d_strip*L/n) indexed groups with each positive-weight item occurring exactly L times, every group full (weight n) except possibly the last, whose weight is d_strip*L mod n. More strongly the last partial group may be any prescribed subset of the K small items of the correct cardinality. For L=0 use no groups. For L>0, each weight-n item goes into L singleton groups. Write jL=Kf+rho with 0<=rho<K. Use f groups containing all K small items, and if rho>0 one partial group containing the prescribed rho distinct small items. The heavy item appears in L new groups, each needing exactly K-j distinct small items. A small item i must appear in these L groups exactly t_i=L-f-1_{i in partial} times. Since j<K, f<=L-1 and 0<=t_i<=L; moreover sum_i t_i=K(L-f)-rho=(K-j)L. Assign item i to t_i consecutive groups cyclically mod L, advancing the group counter by t_i. No item repeats in a group because t_i<=L. Since the total counter length is (K-j)L, each group receives exactly K-j items. Thus each group containing the heavy item has weight s+(K-j)g=n. There are L+f+1_{rho>0}=ceil((n+s)L/n) groups besides the full-weight singleton groups. This proves the lemma for every L, including arbitrary final partial subsets.

## 3. Real tangent equations, common marks and the shared dummy

Use U_i in (C^n)* spanned by w_i covectors (1,lambda,...,lambda^(n-1)) with distinct positive integer nodes across the A-list. On the common B rows use the same U_i, and on the extra B-A rows use the full (C^n)*. For each i take n-w_i marks with x=e_i,y=f_i, and z equal to the coefficient vector of X^l prod_{lambda in row i}(X-lambda), for l=0,...,n-w_i-1. These z are nonzero and span exactly the annihilator of U_i. Total number of marks is m. Their variation on a new second coordinate makes its row-i dual covector lie in U_i; the symmetric statement holds on the new first coordinates. The displayed specialization need not itself span the old core.

For an A x Q strip use the A-list packing for L=Q. For its l-th group G_l use a genuine dummy pair x=sum_{i in G_l} e_i, y=(1,l,...,l^(Q-1)) on the new second-axis coordinates. The dual equation is sum_{i in G_l} sum_{j=0}^{Q-1} l^j H_{ij}=0. For each row i, its Q occurrences have distinct l, so changing its Q covector inputs to the corresponding evaluations is an invertible Vandermonde transformation. In these input coordinates the equations for different groups are separate. Each full group uses either a singleton full row or n distinct covector nodes, hence is invertible on its variables. A partial group's remaining image is precisely the span of its chosen small-item nodes. Do the same for the P x B strip, transposing x/y, with the B-list and L=P.

Let r_H=Q*d_A mod n and r_V=P*d_B mod n. If either remainder is zero, or their sum exceeds n, separate ceilings already give the ceiling of the sum. Otherwise 0<r_H,r_V and r_H+r_V<=n. Both are divisible by g. Prescribe disjoint final partial subsets of the K small items, of sizes r_H/g and r_V/g; this is possible because their sum is <=K. Their node spans have zero intersection. Replace the two last pairs by the single dummy (x_H+x_V,y_H+y_V,0). Its cross terms belong to the old A x B core and the new P x Q corner. With these two regions killed, its equation is u_H+u_V=0, where the two u belong to disjoint spans. Thus both vanish and both strips vanish. The number of strip dummies is exactly ceil((Q*d_A+P*d_B)/n).

Pad all old factors with zeros and add P*Q coordinate dummies on the new corner. The corner is then killed. The old-core full-rank minor exists by hypothesis, while the strip-restricted full-rank minor exists by the construction. Both are polynomials in the COMMON marked-factor variables, with independent additional dummy variables; their product is nonzero over C. Choose factors where both minors are nonzero and all m marked third factors remain nonzero. With old and corner dual entries zero, the strip equations then force every remaining entry to vanish. This proves Theorem 1 using the actual rank-one tangent equation. It is not a claim that the explicit strip specialization is itself a full-core specialization.

## 4. All prior explicit base quadrants, with no rounding loss

Let n>=3,A_*>=n+1,h in {0,1}, m=(A_*-1)(n-1)+1-h, B_*=m+h, R_*=m+h*A_*. F038's grid and difference-Vandermonde proof gives a full marked base A_* x B_* x n. We use it as an established mathematical lemma in this project (not Lean accepted). B_*>=A_*. Here d=A_*+n-2+h. The new row budget always holds. If s>0 and k=1 then necessarily A_*=n+1,h=0,d=2n-1, and k+K=n+1=A_*. If k>=2 and s>0 then A_*=(k-1)n+s+2-h >= (k-1)n+2 >= k+n >= k+K. The divisible case requires no further condition. Note that the old F040 row bound fails when A_*=n+1,h=0 and n>=3 (it asks for 2n-1 rows rather than n+1).

The base equality is nR_*+m(A_*+B_*-2)=A_* B_* n. Theorem 1 therefore proves, for **every** A>=A_*,B>=B_*,

    R_min = ceil((A*B*n-m*(A+B-2))/n)

terms suffice with m marks. This is also necessary by counting each marked tangent's at most A+B+n-2 dimensions and each dummy's at most n dimensions, so it is the exact full-spanning threshold in this growing quadrant. The expression is >=m there. No divisibility condition on the two growth widths remains. It removes the extra rounding term in F039 for every one of the F038 base quadrants, including the F040 exception.

**Global consequence with variable block widths.** For an ordinary format a x b x c, let r be its expected ceiling. If there is a partition b=sum_i n_i, n_i>=3, with A_{*,i}>=n_i+1, h_i in {0,1}, m_i=(A_{*,i}-1)(n_i-1)+1-h_i such that a>=A_{*,i}, c>=m_i+h_i, sum_i m_i<=r, and

    n_i*r+m_i*(a+c-2)>=a*c*n_i

for each i, then generic rank equals r. Apply the previous theorem to (a,c,n_i), pad each local witness to r terms by dummies, allocate disjoint marked label sets of sizes m_i. The same r first/long-axis factors occur in all blocks, with independent block-local third factors. Their rank-open loci intersect by the nonzero polynomial product. In the ordinary tensor the first/long-axis derivatives of marked labels lie in their own block, and the split-axis derivatives vary each block independently. Thus the genuine global tangent is full. Parameter count supplies the lower bound. This is a sufficient criterion, not a proof that all triples admit such partitions.

## 5. An infinite family crossing the old joint row-budget failure

For n>=4, 1<=P<=n-3, K0>=1 put

    A_*=n+1, m=n(n-1)+1, B_*=m, R_*=m,
    a=n+1+P, D=n(P+2)-1, T=n*K0+1-P,
    b=D*T-a+2, c=m*T, r=m*b/n.

Then b is divisible by n (D=-1 mod n, T=1-P mod n, a-2=P-1 mod n), and D=an-m. The equality D*c=m(a+b-2) yields r*(a+b+c-2)=a*b*c. Also b>=a since T>=4 and D>=3n-1, and c>=b since m-D=n(n-P-3)+2>0. To check critical range, (a-1)(b-1)-c=((a-1)D-m)T-(a-1)^2, where (a-1)D-m=(P+1)(n^2-1)+nP(P+2). Since T>=4, P>=1 and a-1<=2n-3, the difference is positive. Thus these are ordered critical formats and r is the expected integer rank.

The F038 h=0 base at n+1,m,n is full, with d_A=2n-1 and d_B=m(n-1). The new budget k+K=n+1 holds; old F040 budget 2n-1>n+1 fails. The widths P and Q=c-m=m(T-1) have remainders r_V=P*d_B mod n=n-P, r_H=Q*d_A mod n=P, respectively. Their sum is n; sharing saves exactly one term versus separate ceilings. Theorem 1 reaches the exact local threshold r, because nR_*+m(A_*+B_*-2)=nA_*B_* and the global equality above. Split b into b/n width-n blocks with m marks each, as in Section 4. Hence all these formats have generic rank r.

An additional smaller illustrative family (not a novelty claim relative to previous research) uses n=5,A_*=6,m=21,P=1. For b=15+10t, c=30+15t, a=7, r=63+42t, t>=0, D=14 and D*c=m(a+b-2). Both remainders remain 1 and 4, and the same joint theorem gives the exact rank. The old row budget is 9>6. These families distinguish the new joint theorem from the prior sufficient construction, but may overlap other known rank results.

## 6. Reproducible finite checks and remaining issues

Executed `python verify_F041.py` in the local directory with the adjacent prior F040 verifier (its original Jacobian construction and exact Gaussian elimination are reused). The new combinatorial packing code is independent of F040's packing code. Log `verification.log`:
- 56,480 exact integer packing checks; 17,841 share the final point; 9,960 fail the old sufficient budget.
- 5,626 arithmetic checks of prior base budgets; 13,968 exact ordered/critical and perfect-count checks of the new three-parameter family, including exact one-point saving.
- Six original tangent strip-restriction matrices in each of GF(1009) and GF(1013), all full. Four per prime test the exceptional A_*=n+1,h=0 bases of n=4,5,6,7. Three grid bases in each field also full. The n=7 test is a strip test, not a full-base verification.
- 7 x 15 x 30, r=63: same literal common-factor configuration across all three width-5 blocks, each rank 1050 over GF(1013). Separate executed command `python -c 'from verify_F041 import global_case; global_case(1013,True)'` verified the original 3150 x 3276 Jacobian at full row rank 3150. Log `full_global.log`. No floating point rank computations. This one direct finite certificate is a supplement, not the proof of the infinite family. Factor generation is seeded and reproducible.

No Lean/lake executable was available (`command -v` returned no path); no new Lean kernel acceptance or official PR alteration. Theorem 1 still assumes a full old base and the row-count bound. Section 4 removes the two separate-ceiling loss for all F038 bases, but does not establish starting witnesses for arbitrary m or general gluing when disjoint block marks exceed r. In particular F040's obstruction for overmarked blocks remains; no unrestricted local formula is claimed. Original Friedland conjecture is unresolved. Reference: Friedland, arXiv:0805.3777 Conjecture 5.1; project records F038-F040.
