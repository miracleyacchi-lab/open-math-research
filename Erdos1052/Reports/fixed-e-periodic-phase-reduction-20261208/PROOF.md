# Fixed-e high-phase cover and uniform long-period reduction

2026-12-08 JST. Status M/C/O: paper proof, exact finite arithmetic regression, general fixed-e finiteness and H2 OPEN.

## Continuity

Starting ledger e3e63ce53b169a64d2de40b763d4197dfc847a40 (5001 lines, 1,564,458 characters) retrieved. Previous interrupted joint-valuation proof confirmed saved: commit 198bbdc80d4e2e736520e97b9d0429fa38a64b62, blob 77871a8deb524a409a18d74d30f6c97543a2878a, fetched at immutable commit. Local prior proof and audit examined. Compared ledger's earlier pure caps, no-carry for cyclotomic packets, bounded-transfer divisor cones, charged-root and signed-order results. The new cover applies to arbitrary nested intrinsic subtrees, not just cyclotomic/source packets. New approximation result does not assume a bound on number of long blocks or word length. Public Erdős #1052 and Formal Conjectures listed OPEN at retrieval; external working report confirms fixed-count finiteness, not fixed-e general finiteness. Earlier primary-literature audit inherited, not an exhaustive fresh reread or archive-wide independent reproof. No change to original H2 or its e-parity scope.

## 1. Setup

Assume positive exact balance E with distinct ordinary primes outside {2,5}. Keep disjoint binary and five forests D2,D5, H(D2)=a-Y, W(D2)=X-c, c=v5(2^a+1), X<=e, and F(D2)=T_X/(1+2^-a), where F(S)=prod_(p in S)(p+1)/p. The two-source identities and nonempty D5 imply 1<T_X<2, Y=floor(log2(5^X)), X>=1. Set l(w)=floor(log2(5^w)), T_w=5^w/2^l(w), w>=0; T_0=1. Complete intrinsic subtree T(p) of root p has H_p,W_p and F(T(p))=2^H_p 5^W_p/p. Since p ordinary, equality to T_(W_p) is impossible. All arguments concern actual finite forests, except explicitly labelled real deformation limits.

## 2. Unconditional high-phase cover and low-phase charged ancestor witness

Call a subtree high when F(T(p))>T_(W_p), equivalently p<2^(H_p+l(W_p)). For ANY nonempty collection of vertex-disjoint high subtrees let W_A=sum W_j, V_A=sum l(W_j). Then T_X>F(D2)>=prod F(T_j)>5^W_A/2^V_A, and V_A<=l(W_A)<=Y. Consequently X'=X-W_A>=1, Y'=Y-V_A>=0, and 5^X'/2^Y'>1. The floor-sum inequality Y>=V_A+l(X') gives Y'>=l(X'); strict ratio >1 gives the reverse, hence

**W_A<=X-1, Y=V_A+l(X-W_A), T_X=prod_j T_(W_j) * T_(X-W_A).** (1)

For an empty collection the same identities hold directly. In particular the two-group split W_A,X-W_A is no-carry as well. This elementary result uses no periodicity, depth, branching, prime-count or e-parity assumptions.

All intrinsic subtrees form a laminar family (two subtrees intersect only when one contains the other). Take all maximal high subtrees. If c=0, they cannot cover all charge X by (1); at least one genuine charged vertex v lies outside their union. Every ancestor p of v, including v itself, then has

**F(T(p))<T_(W_p), equivalently p>2^(H_p+l(W_p)).** (2)

For c>0 the same conclusion holds if l(X-c)+l(c)<l(X): covering all X-c would give Y=V_A+l(c)<=l(X-c)+l(c)<Y. This implies X-c>0. More generally, define M(X,c)=max{w in [0,min(X-c,X-1)] : l(w)+l(X-w)=l(X)}. At least X-c-M(X,c) units of genuine five charge are outside the maximal high-subtree cover; count is charge, not number of vertices.

On every ancestor in (2), b_p=ceil(p/2^H_p)>2^l(W_p) and b_p<=5^W_p<2^(l(W_p)+1), so b_p is not a power of two. Apply the previous bounded-seed periodic suffix and modular orbit theorem: for ANY pure periodic block above this ancestor, with mu=v2((A-1)p-B)-H_p>0, its seed is b_p, and any odd prime divisor ell of b_p gives k<ell<=5^W_p<=5^X. Thus at least one charged ancestor path admits no mu-positive block of k>=5^X repetitions when c=0 or the indicated carry occurs. This is independent of period length and multiplier magnitudes. Does not constrain arbitrary nonperiodic paths, blocks with mu<=0, or all charged ancestor paths.

## 3. Exact periodic factor and bounded-seed approximation

Use ANY genuine pure unary block with k>=1 repetitions of a positive integer word, multiplier A=2^s, intercept B, map f(p)=Ap-B, input p with intrinsic H,W, D=(A-1)p-B, mu=v2(D)-H>0. Prior suffix reconstruction (fixed-e-joint-valuation-20261208, section 2) gives a shortened first height u>=1, omitted part eta>=0, rotated period f_*(z)=Az-B_*, shortened suffix g(z)=2^H z-C, and seed b=ceil(p/2^H) in [1,5^W], satisfying

p=2^H b-C, 0<C<2^H, D=2^H((A-1)b-2^eta B_*).

Since actual F(T(p))<2, b>5^W/2. Define z0=C/(2^H b) and z=2^eta B_*/((A-1)b). The relation D gives z=z0+B/((A-1)2^H b)>z0>0. The virtual shortened suffix starts at b and its first output M=2^u b-1 is >=3: if b=u=1 then W=0, z0>=1/2 and F(T(p))>=2, contradiction. All following virtual labels strictly increase, hence M<=p. The first full step from rational seed b/2^eta is exactly M. For any prime ell|M, the phase-labelled affine permutation orbit modulo ell contains zero, and from actual p returns to a zero at positive time in at most ell copies. Since p>=M>=ell and future labels larger than p, primality forces k<ell. Similarly an odd prime divisor ell|b gives k<ell. Thus

M>=k+1; if k>=5^W then b is a power of two, necessarily b=2^l(W).

The infinite periodically repeated sum B_*/(A-1) equals the sum of 2^(-partial height sums) for the rotated word repeated infinitely, starting with height u+eta. Since all heights positive, this is <=2^(1-u-eta). Also z0>=2^-u/b by the first shortened step. Therefore

**0<z0<=z<=2/(M+1)<=2/(k+2), z<=2z0.** (3)

Let V=A^k, q=V(p-B/(A-1))+B/(A-1) be actual block endpoint. The block factor is Vp/q. Define zhat=z-(z-z0)/V, so z0<=zhat<=z. For b dyadic, the complete subtree at q and the input subtree multiplied by infinite-repeat factor satisfy the exact identities

**F(T(q))=T_W/(1-zhat), F(T(p))*p(A-1)/D=T_W/(1-z).** (4)

In particular both factors exceed T_W. For W=0, F(T(p))-1=z0/(1-z0)<=2/k and z<=2z0<=2*sum_(r in T(p))1/r, since 1-prod r/(r+1)<=sum 1/(r+1). Hence EVERY label in the pure input subtree is >=k/2. No primality of virtual suffix labels assumed; actual p and actual future period labels genuine.

## 4. Uniform aggregate estimate, independent of number of blocks

Fix integer m>=2, K=2^(m+2)>=5^X. Select disjoint input subtrees of mu-positive blocks each with k_j>=K. All seeds dyadic by section 3. Total charge W_A<=X-c, so at most X selected subtrees are charged. By (3) each charged subtree contributes z_j<=2/K. For pure subtrees, their union S is a genuine complete pure forest; every label >=K/2>2^m. A direct uniform pure tail bound is

sum_(r in S,r>2^m)1/r <= (2m+2)/2^m.

Proof: choose one child at every nonleaf, partition into disjoint ascending paths beginning at distinct pure Mersenne leaves 2^h-1 with h>=2. Each upward step satisfies q-1>=2(p-1). A path tail beyond 2^m has reciprocal sum <=2/2^m, and its entire sum <=4/2^h. For h<=m there are <=m-1 choices of h; for h>m sum the geometric series 4 sum 2^-h=4/2^m. No bound on leaves, branching or depth. Combining with (3) yields

**sum_j z_j <= E(m,X):=(4m+4+X/2)/2^m.** (5)

The estimate is uniform in the number of selected blocks, even arbitrarily many pure ones. It also bounds sum zhat_j. This improves a bound obtained by multiplying number of blocks by 2/K, and requires no count cap. Product inequality prod(1-z_j)>=1-sum z_j is valid even when RHS negative.

## 5. Two exact applications and residual phase reduction

(A) ACTUAL SOURCE. Select a nonempty family as in section 4 with every endpoint q_j a genuine true source root of D2, so the selected complete endpoint trees are disjoint and the complement C0 is complete. Then the exact actual source equation and (4) give

T'=5^(X-W_A)/2^(Y-V_A)
   = F(C0)(1+2^-a)/prod_j(1-zhat_j).

(B) CONE. In the preceding periodic cluster nonnegative-deformation construction, suppose ALL active blocks have mu>0 and k_j>=K (or compress only positive-mu blocks, leaving other rows individually marked). Their input subtrees are disjoint complete components of the fixed core C. Removing those leaves a complete fixed residual forest C0. The inherited exact rational limit identity and (4) give

T'=F(C0)/prod_j(1-z_j).

No assertion that every direction has only positive-mu active blocks. These two applications are distinct; (A) needs actual true-root endpoints, (B) needs active inputs at fixed core roots, not actual true roots.

By section 2, T'=T_(X') where X'=X-W_A>=1, Y'=l(X'). Thus the residual phase is a smaller-transfer phase if W_A>0. In either application,

**0<T_(X')-F(C0)<2(E(m,X)+2^-m).** (6)

Indeed for (A), a>=K>=m since at least one selected block has >=K rows. Use 1-prod(1-zhat)<=sum zhat and 1/(1+2^-a); for (B) omit the source correction. The residual five charge satisfies W(C0)<=X'-c, but C0 need not itself be a binary source of any exponent. Thus (6) is a rigorous reduction to a smaller rational target, NOT an induction proof of general fixed-e finiteness.

## 6. Quantitative residual-root bound and exclusions

Write Q0=prod_(roots of C0) p (1 for empty), an odd integer; F(C0)=2^H(C0)5^W(C0)/Q0. Strict gap in (6) is a nonzero rational difference with denominator dividing 2^Y' Q0, so >=1/(2^Y' Q0). Hence

**Q0 > 2^(m-Y'-1)/(4m+5+X/2).** (7)

In particular if Q0 bounded (including C0 empty), not all these blocks can have arbitrarily long repetition counts, regardless of their number, word lengths, heights, or forest size. Explicitly put l0=ceil(log2 Q0), m=8(X+l0+2). Then K>=5^X, and 2(E+2^-m)<1/(Q0 2^(3X)), since 4m+5+X/2<=2^(m/2) for m>=24 (the linear-vs-exponential inequality persists by increments of 1), and m/2>3X+l0+1. This contradicts rational separation since Y'<3X. Therefore at least one selected repetition count satisfies

**min_j k_j < 2^[8(X+ceil(log2 Q0)+2)+2].** (8)

For Q0=1 this is a bound depending on e alone, with no count/word length assumption. It is NOT a bound on every k or on a.

Additional corollary using the inherited all-size three-free pure bound F<=767725404160/576249850323<4/3 (zero-charge-quotient-rigidity section 2.2, read in this turn): if e odd (3 in D5), C0 pure, and T_(X')>4/3, then T_(X')-F(C0)>1/(3*2^Y'). Already m=8(X+2) makes (6) smaller than this gap; at least one selected block has k<2^(8(X+2)+2), independent of Q0. More generally the inherited all-pure cap C*=1180591620717411303424/600933325557896522919<2 yields the same type of fixed-phase exclusion if C0 pure and T_(X')>C*, using its fixed denominator. No new pure cap is claimed.

## 7. What remains

The arbitrary-subtree charge-cover theorem and bounded-repetition witness are unconditional within their c/phase hypotheses. The long-block aggregate estimate and root-product lower bound are valid without a bound on number of selected blocks. They expose a remaining residual forest with strictly smaller transfer if charged long blocks are removed. However there is no proof every large a has the required long blocks, that all active blocks have positive mu, that residual Q0 is uniformly bounded, or that arbitrary complete residual forests cannot approach the smaller rational target. No bound on total leaves, nonperiodic complexity, a at fixed e, or a uniformly in e. General fixed-e and original H2/#1052 OPEN. No official submission, old-repo, role/lease, or automation changes.

## Verification

New local exact Python/SymPy audit executed twice after adding the high-phase cover tests, byte-identical outputs. 787 suffix/phase identities and repetition controls (767 synthetic dyadic-seed fixtures, 553 long synthetic); 294 genuine local mu-positive candidates, 20 genuine local block controls including 2 with multiple periods, ZERO genuine long local controls; 12000 pure-tail comparisons on disjoint genuine complete forests, 10000 phase partitions (1618 positive residual phase), 1618 rational gap comparisons, 2500 product inequalities, 5100 explicit threshold comparisons, 1505 genuine local high-phase-cover tests (includes 3 actual E outside H2), 495 low-phase charged-witness controls. Counts overlap. Synthetic word fixtures not asserted prime; no H2 witness, no proof by finite tests. No Lean/Lake found in local PATH, no kernel or axiom audit. Full exact audit and output retained locally; publish verification record. Sources: current public problem page https://www.erdosproblems.com/1052 and Formal Conjectures listing open; prior literature and local pure-bound sources inherited, not claiming world priority.
