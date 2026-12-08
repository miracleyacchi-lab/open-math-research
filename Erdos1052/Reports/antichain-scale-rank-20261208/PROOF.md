# Antichain scale separation: polynomial-size exponent bound for arbitrary branching high cuts (2026-12-08 JST)

Status M/C/O. Continuation of linear-path-cycle-20261208 (proof blob 721ad0f9b152ca29deb23e39603ffab1d6f686f1) and boundary-allocation-rank-20261208. Start ledger 10acfcab02fb7dc3a9ea71cabfb5646d80e9b9a6 (1,476,204 characters), fetched complete and searched for overlap. Exact assigned H2 declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 unchanged, both e parities and all original conditions. This is an elementary bound for exact high-cut polynomial matches, not a proof that all solutions give such matches. Earlier antichain expansions, cluster separation, positive-axis deformation, and fixed-polynomial cut reduction are inherited. New step: signs and macroscopic scale give a decreasing-weight dependency DAG, replacing the exponentially costly determinant by a polynomial in the number of high vertices. Not an archive-wide independent reproof or world-priority claim.

## 1. General setting

Let beta>=2 integer, g>=1 integer, x=beta^g. Fix real t>0. Let P,Q be integer polynomials, d=deg P>=1, leading coefficient of P positive, P(0)=0, Q(0)>0, Q(z)>0 for every real z>0. Let U be ANY nonempty finite rooted forest with r vertices, positive real labels f_v at the given point, and positive integer multipliers m_v=b_v beta^h_v (b_v>=1, h_v>=0 integer). Suppose
 f_v=m_v prod_(children w) f_w-1,
 Q(x)=C prod_(roots v) f_v, P(x)=C prod_(all v)m_v,
 C>=1 integer, and f_v+1>=x^t for all v in U.
In actual source cuts C=gcd(P(x),Q(x)), b_v=gamma^w_v A_v, where A_v is product of low children, beta,gamma are 2,5 in either order. The theorem does not require distinct/primality of labels and is applied only to exact matching cuts.

Choose ANY exceptional vertex s; B=prod_(v!=s)b_v. Define L=max(1,ceil((d+1)/t)), eta=min(t,1)/2, H=ceil(2(d+1)/eta)+1, S=sum_(j=0)^H L^j, K=max(1,2/eta,2LS+1), D=d+deg Q+3. Let A be the number of nonempty antichains of U; J=1+ceil(log_beta(B^2 (A+1)(||P||_1+||Q||_1+C))). Then

**g <= K D (r+1)^L J.**                       (T)

This is valid for all finite depths, widths, branching, without assuming r fixed. The multiplier K D (r+1)^L is polynomial in r for fixed d,deg Q,t; constants are not degree-independent and may be large. If g<=J it is immediate. Assume g>J for the rest.

## 2. Antichain expansion, eliminate one exceptional row

For subtree U_v let M_v=prod_(w in U_v)m_w, H_v=sum_(w in U_v)h_w, b(U_v)=prod_(w in U_v)b_w. Write M=prod m_v, Htot=sum h_v. Then M_v>=f_v+1 by induction, and normalization gives
 f_v/M_v=prod_(children w)(f_w/M_w)-1/M_v.
Thus Q(x)/P(x)=sum_(I antichain, incl empty) (-1)^|I| prod_(v in I)1/M_v. This is exact by recursive expansion, including multiple roots.
For v not ancestor-or-self of s set lambda_v=H_v, so 1/M_v=beta^-lambda_v/b(U_v).
For v ancestor-or-self of s set lambda_v=d g-(Htot-H_v), so
 1/M_v=C b(U minus U_v) beta^(d g-lambda_v)/P(x).
Each antichain contains at most one of the latter kind. For every nonempty antichain I, the contribution to the cleared equation
 B(P(x)-Q(x))+ sum_(I nonempty) (-1)^|I| B P(x) prod_(v in I)1/M_v=0
is a sum of integer-coefficient powers of beta with exponents
  d g-sum_(v in I)lambda_v-j g, j>=0 integer.
If I avoids all ancestors of s, j=d-k for the coefficient P_k, and integer coefficient (-1)^|I| (B/prod b(U_v)) P_k. Otherwise the P cancels, j=0, integer coefficient (-1)^|I| C B b(U minus U_v)/prod_(w in I minus {v}) b(U_w). Subtrees of an antichain are pairwise disjoint; denominators divide B or the indicated complement product. Every singleton has its leading (j=0) coefficient strictly negative. Terms of B(P-Q) have exponent k g. Retain duplicate monomials separately, discard zero coefficients. All coefficients have absolute sum <=N=B^2(A+1)(||P||+||Q||+C). In the ancestor case each coefficient <=C B^2; in the other <=B||P|| per antichain. At most T=D(A+1) terms including all powers in B(P-Q).

For any antichain I,
 x^(t |I|)<=prod_(v in I)(f_v+1)<=prod_(v in I)M_v<=M=P(x)/C<=||P|| x^d.
Since g>J>=log_beta||P||, width<=L. Hence A+1<=sum_(k<=L) binomial(r,k)<=(r+1)^L (encode ordered subsets padded with zeros). Also
 tg-J <= lambda_v <= (d+1)g,
and **sum_(roots v)lambda_v=d g** exactly. Lower bound: for nonancestors M_v=b(U_v) beta^lambda_v>=x^t, b(U_v)<=B. For ancestors, M_v=P(x)/(C b(complement) beta^(d g-lambda_v))<=||P|| beta^lambda_v. Upper bound: ordinary H_v<=log_beta M< (d+1)g and ancestor lambda_v<=dg. Root sum follows from H_complement of the unique star-containing root being sum H_v of all other roots.

## 3. Zero-cluster signs and decreasing-weight recursion

Sort the retained terms by integer exponent; split adjacent gaps >=J. Every cluster has exact sum zero (shift all exponents if negative; the lowest cluster sum is divisible by beta^(next minimum) and has magnitude <=N beta^(current maximum)<that integer; iterate). Cluster width <TJ=:Delta.

If Delta>=eta g/2, then g<=2TJ/eta and (T) follows. Otherwise lambda_v>=tg-J>=eta g for every v, since J<=Delta<eta g/2, and eta<=t/2. For each vertex v look at the cluster containing its NEGATIVE leading singleton term of exponent dg-lambda_v. It has a strictly positive partner term (zero cluster). Select one such partner.

(a) If partner comes from B(P-Q), exponent k g, then |lambda_v-(d-k)g|<=Delta.
(b) Otherwise it is indexed by nonempty antichain I and j>=0, with
 |lambda_v-(sum_(w in I)lambda_w+j g)|<=Delta.
It cannot be a leading singleton since those are negative. Thus either |I|>=2 or j>=1. In either case every w in I has lambda_w<=lambda_v-eta g+Delta<lambda_v-eta g/2 (eta<=1). In particular v not in I. The chosen dependencies go strictly down in weight, so have depth at most H given all weights lie between eta g and (d+1)g. This depth bound does not require fixed r. By induction, choose integer k_v with
 |lambda_v-k_v g|<=Delta S.
Indeed case (a) sets k_v=d-k, case (b) sets k_v=j+sum k_w, giving error <=Delta+sum errors, at most Delta times the geometric depth sum. The k_v may have either sign; no positivity assumed of their slopes.

If g<=(2LS+1)Delta, (T) already follows. Suppose instead g>(2LS+1)Delta. Associate formal integer slope dg's coefficient d minus sum k_v minus j to each antichain term, and k to the B(P-Q) terms. Every term's actual exponent differs from its slope times g by <=L Delta S. Two terms in one cluster have exponent difference <Delta, hence slope difference times g has absolute value <=(2LS+1)Delta<g. Their integer slopes must coincide. Also sum_(roots v) k_v=d exactly, because sum lambda_v=dg and number of roots<=L.

## 4. Deformation contradiction; careful at polynomial zeros

Let z=x u for u>0. For each nonancestor of s set M_v(u)=M_v u^k_v. For each ancestor-or-self of s set
 M_v(u)=M_v [P(z)/P(x)] u^(k_v-d).
These formulas implement the chosen slopes: if P(z)!=0, the cleared equation in Section2 at these substituted subtree products has each term multiplied by u^slope. Within each zero cluster the slope is the same, so the total equation remains zero.
Define m_v(u)=M_v(u)/prod_(children w)M_w(u) where defined. For ancestors strictly above s the common factor P(z)/P(x) cancels against their unique child containing s; for s the numerator alone contains it. For all other v there is no such factor. Consequently these multipliers extend continuously for ALL u>0, even when P(z)=0, with all denominators after cancellation nonzero. Reconstruct f_v(u)=m_v(u)prod f_child(u)-1 recursively, continuous.
Product of M_v(u) over roots is P(z)/C because sum root k_v=d, there is exactly one star-containing root, and product at u=1 is P(x)/C. This product equals product m_v(u), first away from P zeros, then by continuity. Using the normalized antichain expansion away from zeros, the deformed cleared equation gives C prod f_root(u)=Q(z); extend through zeros by continuity. All labels are positive at u=1. Any zero for a nonroot label at u in (0,1) makes its parent's label -1 there, and continuity and positivity at1 imply a parent zero between u and1. Iterate to a root, contradicting Q(z)>0. A root zero directly contradicts it. Thus all labels positive on (0,1]. Recursion gives
 P(z)/Q(z)=prod_(v in U)(1+1/f_v(u))>1
there (multiply row identities and telescope). This contradicts P(0)=0,Q(0)>0 by letting u->0. Therefore g<=K T J, which implies (T).

## 5. Consequence for genuine five-source fixed-polynomial matches

Fix P,Q as above, coprime over Q[X], and t>0. At a genuine cut let beta=5,gamma=2, m_v=5^h_v 2^w_v A_v with w_v>=1, A_v product of low ordinary children. Integer Bezout bounds C=gcd(P(x),Q(x))<=D0. Inherited classical p-adic logarithmic estimate (Yu1999, Acta Arith.89,337-378 DOI10.4064/aa-89-4-337-378, Theorem1; prior linear-path proof Section3) gives sum w_v<=v2(P(5^g))=O(log(2+g)); hence r=O(log(2+g)) for all high forests, no width or length cap assumed. This consequence does not use a bounded valuation premise.
With A+1<=(r+1)^L for g>J, we have J<=2 log_5 B+L log_5(r+1)+O(1); if g<=J and the antichain count is not yet bounded by width, width itself follows for sufficiently large g from x^(t|I|)<=||P|| x^d, independently of J. So the bound holds for all sufficiently large g. Theorem (T) and B=2^(sum_(v!=s)w_v) prod_(v!=s) A_v yield for EVERY star
 log_5 prod_(v!=s) A_v >= c g/(log(2+g))^L - O(log(2+g)),
hence >= c1 g/(log(2+g))^L eventually. Taking s the largest A_v, any match at sufficiently large g needs r>=2 and second largest A_(2) obeys
 A_(2)>=5^(c2 g/(log(2+g))^(L+1)).
Constants effective given fixed P,Q,t and an effective Yu bound; for effectivity take rational t or an explicit positive rational lower bound. The argument excludes concentrated boundary allocations, e.g. one ordinary prime times a cofactor of size g^D for fixed D, or all but one row having total log mass o(g/log^L g), **for arbitrary branching and depth**, not just a single path. No fixed width assumed: it is forced by the high-scale threshold. It does not exclude dispersed boundary mass, or all exact truncations. For beta=2 the general inequality (T) holds, but v5(P(2^g)) does not bound r because w_v can vanish. For fixed-polynomial deficient cuts the inherited Subspace Theorem reduction still has fixed-polynomial/fixed-scale hypotheses. No uniformity in moving degree or t->0, no forced deficient cut for every actual E. Fixed-e escape, bounded/unbounded X and literal H2 remain unresolved.

## 6. Verification and sources

audit.mjs exact BigInt two identical author runs, commit 88564b02ea33a9f874b8c4db8347972236752ac6 blob a2151dfb31e590e1e627c112cf0f1a0fd6b5aa01 exact readback. 180 synthetic positive forests (max10 vertices,width7); 38 genuine high cuts from three known E outside H2; 6089 nonempty antichains; 1110 exceptional-row tests/zero-cluster/root-weight checks; 111099 term checks; 7328 singleton positive-partner/subtree weight checks; 10980 abstract decreasing-weight recursion steps. Artificial polynomial controls not genuine leading truncations; abstract recurrence checks not actual forest solutions. Counts overlap. No analytic theorem proven by tests. No new Lean/kernel/official checker or submission.

Current indexed sources: https://www.erdosproblems.com/1052 OPEN; Subbarao-Warren 1966 DOI10.4153/CMB-1966-018-4; Graham 1989 DOI10.1080/00150517.1989.12429544; Yu1999 publisher DOI above; Evertse2011 Theorem1.1 indexed text https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf ; Maciejewski arXiv:2605.20475 abstract explicitly bounded-box/thinness not finiteness. Direct Yu PDF open failed this run; previous ledger records primary theorem text/screenshot checked; not claimed freshly reread. Previous comprehensive literature audit retained, no claim all literature reread. No official submission, old repo, role/lease or automation change. H2 OPEN.
