# Erdős 1052 — strict transfer increase under arbitrary binary-support inclusion

2026-12-04 JST. M: elementary paper proof. C: executed exact BigInt arithmetic checks. O: original H2 remains open. The new theorem is a necessary restriction on actual pairs of balances, not an assertion that arbitrary pairs are comparable. No unproved uniform bound on a,e,X, number of leaves, exceptional vertices, or prime sizes is assumed.

## 1. Setting and provenance

Assume the exact FiveSupport balance E
    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where a,e>=1 and P consists of distinct ordinary primes outside {2,5}. Ordinary prime valuation one gives complete hereditary ordinary-child closure and unique incoming supply, including the sources. The ordinary roots are exactly the ordinary factors of the two source integers. Ordinary edges strictly descend. Write D2,D5 for the two disjoint source forests, h_p=v2(p+1), w_p=v5(p+1), F(A)=prod_(p in A)(p+1)/p, c=v5(2^a+1), X=c+sum_D2 w, Y=sum_D5 h. Exact cancellation and the total valuations give
    (1+2^-a)F(D2)=T=5^X/2^Y, (1+5^-e)F(D5)=2/T,
    1<T<2, Y=floor(log2(5^X)), 1<=X<=e, Y<=a,
    sum_D2 h=a-Y, e=X+sum_D5 w.

Restrict to odd e. Then 3 is a five-source root and no other ordinary vertex is 2 mod3. Odd a would source 3 again. If 4|a, the binary source is five-free and is 2 mod3, impossible because its ordinary factors are 1 mod3. Thus a=2s, s odd. If 5|s, 41 divides 2^a+1 and supplies 3 via 41+1, again impossible. Hence c=1: the order of 2 modulo25 is20, and 25 divides 2^a+1 only at a=10 mod20. Since F(D5)>=4/3, T<3/2.

Starting shared ledger blob 115c043219fd1416a9cff810d96b6fb5fd75cd8d. The previous [transfer-spacing](../transfer-spacing-20261204/PROOF.md) (blob 5498b72f264bc7833266f48d02b99842f05c8e35) already proves X'>X under proper divisibility a|a' in odd-e balances with a>=6. Its analytic growth bounds use both source inclusions after imposing divisibility. The present theorem removes the divisibility hypothesis and uses only actual binary-forest inclusion. The sign-specific elementary doubling consequence is derived separately. Consulted previous [recurrent-path obstruction](../recurrent-path-obstruction-20261204/PROOF.md), [transfer-no-carry](../../Research/2026-12-02/transfer-no-carry/README.md) (blob 0d282b43e36760f3a9ed07332f35d3676772b620), [matched-transfer](../../Research/2026-12-02/matched-transfer/README.md), multiray barrier, older compactness and multiple-rays proofs, and joint-budgets/ANCHOR_RIGIDITY and STRICT_GROWTH. The previous no-unary uncharged-half arithmetic is pinned in [UnaryArithmetic.lean](../../Lean/legacy/phase9-378456c/UnaryArithmetic.lean) (blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19) and [MinusFork.lean](../../Lean/legacy/phase9-378456c/MinusFork.lean) (blob d382ab28ab449355dc3c20711229e51acf302df5); Section 2 rederives the needed minus-half argument. Prior results are not new discoveries. Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. This is targeted review, not exhaustive reproof of all historical files or literature-wide novelty. Original public problem https://www.erdosproblems.com/1052 lists it open. No external analytic theorem is needed for any new result below.

## 2. Elementary positive-charge lemma for the two signed halves

For odd t=2m+1>=7 let
    A_t^eps=2^t+eps*2^((t+1)/2)+1, eps in {+1,-1}.
Their product is 2^(2t)+1; both odd and coprime because their difference is a power of 2. Their genuine ordinary descendant forests S_eps are disjoint and complete. Put f_eps=A_t^eps/2^t=1+eps*x+x^2/2, x=2^-m<=1/8, and W_eps=v5(A_t^eps)+sum_(S_eps)w, H_eps=sum_(S_eps)h. Then
    U_eps=f_eps F(S_eps)=2^(H_eps-t)5^W_eps,
    U_+U_-=T<3/2.
Both W_eps>0. For W_+=0, U_+ is a dyadic power greater than1, hence >=2; U_->=f_->7/8 (strict from x<=1/8 and x^2/2>0), contradiction. If W_-=0, U_- is a dyadic power >1/2 and U_+>1. Therefore U_-=1, H_-=t, F(S_-)=1/f_-. Every leaf is 2^h-1; its factor gives 2^-h<=1-f_-<2^-m, hence h>=m+1. Two leaves would cost >=2m+2>t. The forest is nonempty (A_t^->1 and 5-free) and one leaf forces the entire forest to be a single unary chain. In particular A_t^- is prime.

Here is the needed elementary impossibility of that 5-free pure unary minus half, rederived from the archived arithmetic. Put z=2^m. The source A_t^-=2z(z-1)+1 is 5-free exactly for m=0,3 mod4. Its odd successor part is q_0=z^2-z+1. If m=3 mod4 then q_0 is a multiple of 3 and greater than3, contradicting the one-child prime requirement. If m=0 mod4 then every
    q_j=2^(m-j)(z-1)+1, 0<=j<m,
is odd, greater than1 and 1 mod5, with q_j+1=2 q_(j+1) when j+1<m. Consequently a pure unary forest would require each such q_j prime. When 5|m, write y=2^(m/5); y^2-y+1 divides y^10-y^5+1=q_0, by reduction modulo y^2-y+1 (y^3=-1,y^6=1). This is a proper factor. When 5 does not divide m, the values m mod20=4,8,12,16 respectively give j=1,4,5,4. Direct reduction modulo11, using 2^10=1 mod11, yields 11|q_j. In all four classes j<m and q_j>11, a contradiction. Hence W_->0. This proves the lemma for every odd-e E with binary exponent 2t>=14, without Matveev or a separate no-carry assumption. It uses the actual complete ordinary forest, not an arbitrary selected path.

## 3. Main theorem: arbitrary binary-support inclusion strictly increases X

Consider two actual balances with odd e,e', a>=6 and D2 properly contained in D2'. Claim:
    **X'>X.**
Since both direct five valuations equal1 and all w>=0, X'>=X. Suppose X'=X. Then Y'=Y and T'=T. Exact binary identities imply a'>a, and with B=D2' minus D2 nonempty,
    F(B)=(1+2^-a)/(1+2^-a') < 1+2^-a.                   (1)
Every new label p in B is >2^a, because 1+1/p<=F(B). Every new w_p is zero, and
    sum_(p in B)h_p=a'-a.                             (2)
No primeness assumption is relaxed in these deductions.

Write a'=2t with t odd. The two signed factors A_t^eps defined above contain all actual binary roots. If t<=a-1, then
    A_t^eps <= 2^(a-1)+2^(a/2)+1 < 2^a
for a>=6, impossible: every vertex is at most its own source root, whereas every new vertex exceeds 2^a. Since a is even and t is odd, t>=a+1.

Eliminate t=a+1. Both signed factors are >2^a+1, because
    A_(a+1)^- = 2^(a+1)-2^(a/2+1)+1 > 2^a+1.
Each signed forest must contain a new vertex. Otherwise its ordinary roots all belong to D2 and are old roots: an old nonroot already has an old ordinary parent in D2', so cannot be a new source root. Its signed factor would then divide the old source 5 prod_(old roots)p=2^a+1, contradiction. In each of the two forests choose a minimal new vertex p_eps (none of its ordinary children is new). Its children are old roots; if an old child already had an old ordinary parent, supply would repeat. Their products C_eps (empty product permitted) are disjoint subproducts of the old root product R=(2^a+1)/5. Since new w=0,
    2^(h_++h_-) C_+ C_-=(p_++1)(p_-+1)>2^(2a).
But (2) gives h_++h_-<=a+2 and C_+C_-<=R, hence the left side is at most 2^(a+2)(2^a+1)/5 <2^(2a), since 4(1+2^-a)<5. Contradiction.

Thus t>=a+3. Split the old forest according to its membership in the two new signed forests. Each old complete component lies wholly in one new half, since its actual edges persist. Let R_eps be the product of its old component roots in that half, c_eps=v5(A_t^eps) in {0,1}, and Hnew_eps the sum of h over the new vertices in that half. Define positive odd integers J_eps=5^c_eps R_eps, and integers d_eps=t-Hnew_eps. Then
    J_+ J_-=2^a+1, d_++d_-=a.                       (3)
Each J_eps>1: otherwise c_eps=0 and there is no old component in that half; all new vertices have w=0, so W_eps=0 contradicts Section 2 (t>=9).

Let B_eps=B intersect S_eps'. Exact cancellation inside the new part yields
    J_eps/2^d_eps=(A_t^eps/2^t)F(B_eps).              (4)
For clarity, one may obtain (4) by dividing the ordinary forest cancellation formulas for the whole signed half and its old complete subforest; the latter has ordinary root product R_eps. Their quotient is the product over new vertices and all new w vanish. Equivalently 2^Hnew_eps R_eps=(A_t^eps/5^c_eps)F(B_eps). This works for arbitrary branching and changes of old source-root status.

Put z=2^(-a/2)<=1/8 and x=2^(-(t-1)/2)<=z/2. By (1), 1<=F(B_eps)<1+z^2. Also f_eps=A_t^eps/2^t<=3/2 and |f_eps-1|<=z/2+z^2/8. Therefore
    |J_eps/2^d_eps-1| < z/2+(13/8)z^2 < z.          (5)
If d_eps<=0, J_eps/2^d_eps>=J_eps>=3, impossible by (5). Thus both d_eps>=1. By (3) at least one d_eps<=a/2. For that sign, J_eps is odd and 2^d_eps even, so
    |J_eps/2^d_eps-1| >= 2^-d_eps >= 2^(-a/2)=z,
contradicting (5). This completes the proof.

The threshold a>=6 cannot simply be dropped: the true unitary perfect numbers 60 and87360 have (a,e)=(2,1),(6,1), D2 respectively empty and {7,13}, X=1 in both. They are outside original H2 e>=41.

Corollary: at equal X, with both a>=6 and odd five exponents, distinct binary exponents give incomparable complete binary forests. Each contains a true ordinary source root absent from the other forest (if all its source roots were present, hereditary closure would imply inclusion). In particular at any fixed odd e, D5 and Y and hence X are fixed, and two different exact solutions cannot have one entire ordinary support contained in the other. Indeed their D5 are equal, so inclusion would imply D2 inclusion; if D2 are equal then the source root product fixes a, hence the exact solution is the same. This extends the previous divisibility antichain to all support inclusion relations, without placing any bound on the index prime factors. It does not exclude infinite antichains.

## 4. Elementary doubling in arbitrary coloured-inclusion extensions

Suppose now D2 subset D2', D5 subset D5', with at least one proper, odd e,e', a>=6. D2 must be proper: if equal, X'=X, Y'=Y and any strict D5 inclusion would increase Y. By Section 3, d=X'-X>0 and j=Y'-Y>0. All new charges are nonnegative, so
    a'-a>=j, e'-e>=d.
In fact both exponents strictly increase. The two exact transfer identities give
    1/(1+2^-a) < T'/T=5^d/2^j < 1+5^-e.             (6)
The strict lower and upper endpoints follow from positive source corrections of the second solution; no asymptotic estimate. Distinct powers of 2 and5 give T'/T !=1.

If T'/T>1, then 5^d-2^j is a positive integer. By (6),
    1/2^j <= (5^d-2^j)/2^j < 5^-e.
Hence 5^d>2^j>5^e, d>e>=X, and e'-e>=d>e, so e'>2e.
If T'/T<1, invert the lower bound in (6). Then
    1/5^d <= (2^j-5^d)/5^d < 2^-a.
Hence 2^j>5^d>2^a, j>a, a'-a>=j>a, so a'>2a. The old D2 is nonempty (a>=6 and c=1); therefore a=Y+sum_D2 h>=Y+1>log2(5^X). It follows 5^d>5^X and d>X in this case too.

Thus for EVERY proper coloured inclusion as specified,
    **X'>2X**, and **a'>2a or e'>2e**.
The sign-specific inequalities above are exact. This is an all-range, elementary consequence, not an asymptotic estimate or a uniform cap. It also extends the previous analytic two-solution spacing interval to arbitrary actual coloured inclusion (the earlier analytic theorem can be applied to (6), but is not needed or newly invoked here). An infinite actual inclusion chain would have X_n>2^n X_0; the theorem excludes neither arbitrary faster growth nor infinite incomparable actual support families.

## 5. Verification and open obligations

Executed audit.mjs directly in the JavaScript runtime, using exact BigInt arithmetic, and saved the actual output verification.json. The script tests 301 signed factorizations,250 small-t endpoint inequalities,250 bridge inequalities,40000 large-t endpoint inequalities,125750 dyadic grid cases,500 uncharged minus-half arithmetic cases,32768 transfer-spacing comparisons (287 admissible relaxed comparisons:169 positive,118 negative) and two true small balances demonstrating why a>=6 matters. Reproduce with node audit.mjs. Counts are overlapping arithmetic controls, not a search or verification of all genuine exact solution pairs. The universal proof is Sections 2–4. Git blobs audit.mjs 4b38a5afef825fd2ca8e66cefa58c052bff90312, verification.json ea5dae22bf2b9cda6b57643594528e6a4bd0f96d, read back exact. No local Lean, Lake or elan executable (checked this turn); no fresh kernel or axiom audit, no official submission or role change. No old-repository writes.

Original H2 and Erdős 1052 remain OPEN. The new result rules out all strict fixed-transfer binary-support extensions, and all proper coloured extensions with both exponent ratios at most two. It does not show that an arbitrary infinite family has any actual support inclusion pair. A sequence of finite prefixes of an infinite limit is not a sequence of nested actual exact solutions. The remaining task is to use exact source equations to control incomparable supports (especially fixed-X and bounded-e antichains) and unbounded, possibly very sparse coloured inclusions, without assuming a bound on X, complexity, or total vertices.
