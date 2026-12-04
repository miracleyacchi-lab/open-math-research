# Erdős 1052 — strict transfer increase under divisibility and quantitative separation of common prefixes

2026-12-04 JST. M: mathematical proofs, with external linear-form theorems explicitly identified. C: exact finite arithmetic regressions. O: original H2 remains OPEN. No uniform bound on a,e,X, leaves, exceptional vertices or ordinary prime labels is assumed. The comparison hypotheses between two solutions are essential; neither the existence of a comparable pair nor comparability of arbitrary solutions is asserted.

## 1. Setting and prior work

Use the unchanged balance E:
    (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p,
where a,e>=1 and P is a finite set of distinct ordinary primes other than 2,5. The ordinary valuation at every p is exactly one. Thus ordinary source factors and ordinary successor factors have unique supply, and the complete downward closures D2,D5 of the two sources are disjoint. Every ordinary child is smaller than its parent. Put h_p=v2(p+1), w_p=v5(p+1), F(S)=prod_{p in S}(1+1/p), c=v5(2^a+1), X=c+sum_D2 w_p, Y=sum_D5 h_p. Exact cancellation gives
    1<T=5^X/2^Y=(1+2^-a)F(D2)<2,
    2/T=(1+5^-e)F(D5),
    Y=floor(log2(5^X)), X<=e, 2X<=Y<=a,
    sum_P h_p=a.
Here the direct five-source dyadic valuation is exactly one for every positive e. These identities are established in prior_notes/multiple_rays.md.

Current prior records: recurrent-path-obstruction-20261204/PROOF.md (blob 81a3c2bcfa478e3d783c3737b76f1cbcc2902994), including the nonrecurrence theorem and effective bounded-complexity gap; the previous termination-prefix-mitm-20261204 proof and the archived uniform-tail semantic audit; signed divisor-chain-cap and transfer-no-carry proofs, and the joint-budgets/STRICT_GROWTH.md results on source-deficit monotonicity. These were consulted as relevant original sources, not an exhaustive fresh review of all historical files. The signed transport identity and the uniform tail bound below are inherited and rederived. The comparison of actual solutions in Sections 2–4 is the present deduction. No archive-wide or literature-wide priority assertion. Concurrent lattice-norm-20261204 results were checked in the latest ledger and are not overwritten. The original H2 definition remains the saved target b4cacd7f1dd8fc29de375938c713eb77fdb3a623.

## 2. A strict monotonicity theorem, not just a finite-index sieve

Restrict to two genuine exact balances with odd e,e', a>=6 and a|a' proper. For odd e, 3 is a source leaf, so all other ordinary primes are 1 mod3. Odd a would supply 3 a second time. If 4|a the binary source is five-free, but is 2 mod3, impossible when all its ordinary factors are 1 mod3. Hence a=2s, s odd. If 5|s, 41 divides 2^a+1 because 41 divides 2^10+1 and a/10 is odd. Then 41+1 supplies 3 again, a contradiction. Therefore v5(2^a+1)=1 by LTE (or exact order modulo25). The same holds for a'. Since a|a', write a'=2sk with odd k>=3.

Divisibility of the actual source integers implies D2⊆D2': every ordinary source prime of the old binary source divides the new one, and its complete downward closure is unchanged. Each old source root remains a source root; unique supply prevents any new factor or descendant from hitting the old binary forest. In particular X'≥X, since c=c'=1.

Define A_s^eps=2^s+eps*2^((s+1)/2)+1, eps in {-1,+1}. Their product is 2^(2s)+1 and they are coprime. For odd k let chi(k)=1 for k=1,7 mod8 and -1 for k=3,5 mod8. Then
    A_s^eps divides A_(sk)^(eps chi(k)).
To check this, reduce with x=2^s,y=2^((s+1)/2), x^2=-1 and x+eps*y+1=0 modulo A_s^eps. The larger half is x^k+eps chi(k)y x^((k-1)/2)+1. The four odd residues of k mod8 reduce to either x+eps*y+1 or -x-eps*y*x+1, both zero. This is the prior signed transport identity.

Let Q_eps=A_(sk)^(eps chi(k))/A_s^eps, d0=sk-s. The two quotient factors contain precisely the new binary ordinary roots, with disjoint complete descendant forests S_eps. Neither has a 5 factor since old and new sources both have v5=1. Let f_s^eps=1+eps*x_s+x_s^2/2 where x_s=2^(-(s-1)/2). The exact normalized quotient is
    Q_eps /2^d0=f_(sk)^(eps chi(k))/f_s^eps = R_eps.
Since s>=3, x_s<=1/2 and sk>=9 so x_(sk)<=1/16. The negative half f_s^- increases strictly with s and is <1, whereas f_(sk)^+>1. Therefore R_->1 for either value of chi. Also f_s^+<=13/8 and f_(sk)^±>=15/16, hence R_+>=15/26>1/2.

If X'=X then all added vertices have w_p=0. Exact cancellation of each new ordinary forest gives
    U_eps=R_eps F(S_eps)=2^(sum_{p in S_eps}h_p-d0).
These are integral powers of 2 with possibly negative exponents. R_->1 and F>=1 imply U_-≥2; R_+>1/2 implies U_+≥1. But U_- U_+=T'/T=1, contradiction. Thus **X'>X**. This theorem does not even require e|e'.

For fixed odd e, D5 and Y are determined by the actual five source, hence X is determined by Y. Consequently no two genuine solutions with the same odd e and a>=6 can have one binary exponent a a proper divisor of the other. This is an all-exponent statement, not a scan. It intentionally excludes a=2, since the known pair 60 and87360 at e=1 would otherwise be a counterexample.

If additionally e|e', then D5⊆D5' by the same actual-source divisibility. Since X'>X implies Y'>Y, e'=e is impossible. Thus every genuine proper simultaneous divisibility extension in the odd-e H2 domain increases both a and e and the transfer.

## 3. A quantitative growth obstruction for simultaneous divisibility extensions

Let d=X'-X>0 and j=Y'-Y. Since 2<log2(5)<3, we have 2d<=j<=3d. Put Lambda=ln(T'/T)=d ln5-j ln2. Unique factorization ensures Lambda!=0. The two exact transfer identities and D2⊆D2', D5⊆D5' give the exact interval
    (1+2^-a')/(1+2^-a) <= T'/T <= (1+5^-e)/(1+5^-e').
In particular
    -2^-a < Lambda < 5^-e.
Writing m=min(a,e), we obtain 0<|Lambda|<2^-m. The sign-specific bounds are stronger when Lambda>0, or when a is much larger than e and Lambda<0.

Use Matveev's explicit two-log theorem in its positive rational multiplicative form (D=1,t=2, gamma1=2,gamma2=5,A1=1,A2=2,B=3d). See the earlier all-divisor-power-charge-20261204/PROOF.md, Section 7, and Bugeaud–Mignotte–Siksek's stated version. The coefficient 1.4*30^5*2^4.5*2 is <K=2^32 (use 2^4.5<23). Thus |5^d/2^j-1|>exp[-K(1+ln(3d))]>(12d)^(-K). Since T'/T lies between 1/2 and2, |exp(Lambda)-1|<=2|Lambda|. Therefore
    |Lambda| > (24d)^(-K).
In every such extension,
    **d > 2^(m/K)/24**, K=2^32.
This is effective for every m, with no unknown Diophantine threshold.

For the sharper asymptotic estimate use Luchin–Salikhov–Zolotukhina, Chebyshevskii Sbornik 20(4) (2019), 226–235, Theorem 1, https://www.mathnet.ru/eng/cheb846 (original PDF DOI 10.22405/2226-8383-2019-20-4-226-235). Their lower bound for p+q1 ln2+q2 ln3+q3 ln5 is H^(-gamma) for H>=H0, gamma=14.5640221. Apply with p=q2=0, q1=-j,q3=d,H=j<=3d. As m grows, d must grow (by the effective bound just proved), so for all sufficiently large m,
    **d > 2^(m/gamma)/3**.
More precisely the lower bound is 2^(a/gamma)/3 when Lambda<0, and 5^(e/gamma)/3 when Lambda>0. The numerical H0 is not extracted. The asymptotic exponent is not described as an explicit all-m numerical cutoff.

Since d<=X'<=min(e',a'/2), both new exponents have to exceed d. Let R>=1 be an integer and suppose a'<=R a, e'<=R e. Then d<=Rm, hence 2^(m/K)<24Rm. With b=bitlength(48 R K), m0=4Kb, one has 2^(m0/K)=2^(4b)>=96 R K b=24 R m0. The function 2^(m/K)/m increases for m>=2K (ln2>1/2). Consequently
    **min(a,e)<4 K bitlength(48 R K)**
for every comparable pair with both growth ratios at most R. As a result no infinite chain of genuine simultaneous divisibility extensions can have bounded successive growth ratios. An infinite chain with super-exponentially growing ratios is NOT excluded. Arbitrary exact solution sequences need not contain any simultaneous divisibility comparable pairs. In particular this is not a uniform upper bound on a or e for original H2.

## 4. All-size common-prefix separation, without divisibility hypotheses

Now take ANY two exact balances, arbitrary parities. Write d=|X'-X|>=1 and j=|Y'-Y|. The same lattice argument, exchanging the two balances if needed, gives (24d)^(-K)<|ln(T'/T)|. No assumption on their relative source exponents or containment is needed.

For a finite genuine ordinary forest S and integer b>=1 the prior uniform tail bound is
    sum_{p in S,p>2^b} ln(1+1/p) <= V_b=(2(b+1)^2+4)/2^b.
For completeness partition the forest into disjoint upward paths by selecting one child at each internal vertex, starting at distinct actual leaves ell=2^h5^w-1. Along a path each new p satisfies p_next-1>=2(p-1). The tail beyond B=2^b contributes at most 2 min(1/B,1/(ell-1)). Split possible leaf pairs into 1<=h<=b+1,0<=w<=b (at most (b+1)^2 pairs) and the two exterior geometric tails. Actual leaves are >=3, so 1/(ell-1)<=2/(2^h5^w). The exterior contributions, allowing overlap, are at most (5/2)2^-b+5^-b<=4*2^-b. This proves the stated bound independently of leaf count.

Suppose the two balances agree on BOTH source-coloured ordinary supports through 2^b: D2 intersect[1,2^b]=D2' intersect[1,2^b] and likewise D5. The two low log products cancel exactly. Each high log sum is in [0,V_b], so each source's log-product difference has absolute value <=V_b, not 2V_b. The transfer identities yield
    |ln(T'/T)| <= V_b+min(2^-min(a,a'),5^-min(e,e')).
In particular if all four exponents are >=b, we obtain
    **d > (1/24)*(2^b/[2(b+1)^2+5])^(1/K)**.
As b grows, d grows; using the sharper 2019 theorem then gives, for sufficiently large b,
    **d > (1/3)*(2^b/[2(b+1)^2+5])^(1/gamma)**.
Equivalently for a common cutoff B=2^b the distinct transfer values have separation at least a constant times B^(1/gamma)/(log B)^(2/gamma), asymptotically. No bound on the actual exponents, total leaves, or size of the unrestricted high part was inserted. The prefix must include the source allocation, not only the uncoloured union. A pair with X'=X is not covered by this separation inequality.

The theorem makes a quantitative restriction on possible transfer labels along a common-prefix branch, but does not prove that the branch terminates. Even a highly sparse infinite sequence of transfers may satisfy these inequalities. The remaining cases of fixed X with incomparable a and unbounded X on nonnested sequences must still be addressed. In particular the new recurrent-path theorem does not automatically give a uniform bound on its complexity parameter; we do not assume one.

## 5. Arithmetic regressions, source provenance and limitations

Run python audit.py with Python standard library. Two actual runs produced byte-identical JSON. Counts: 2842 exact signed quotient normalizations and1421 paired product identities, 10000 floor-log transfer differences,13689 zero-transfer dyadic interval tests including3402 admissible relaxed pairs,10800 synthetic inclusion interval checks,10000 integer cutoff endpoints,606 complete local prime trees with9090 exact uniform-tail controls, all five known unitary perfect balances. These counts overlap (e.g. admissible relaxations are a subset of the zero-transfer tests). Tests check formulas and constants; the analytic lower bounds are paper theorems, not proved by numerical tests. None of these controls is a new H2 solution.

Executed audit.py SHA256 afe2f6b3ab3a34bb84719500bb1c8fab0f712b8793ef82eda3adeaacc1b492dd, Git blob 8c2ef05d9d113e7a2f7203cea9a5f1050b6efdf2. verification.json SHA256 d05d9e36e58e3312a9a564a972f57f3e79509c2e7ad38fce374466c5bf1e7c6d, blob 07718f7df394dec4703855af83a1cddac05c636d. Lean and Lake not available locally; no new kernel or axiom verification. No official submission, assignment, or old-repository change. Original H2 and #1052 OPEN. No claim that the finite verification or the new growth condition proves absolute finiteness.
