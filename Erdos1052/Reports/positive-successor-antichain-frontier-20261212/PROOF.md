# Positive signed-successor character obstruction and exponential child frontier

2026-12-12 JST. M/C/O: mathematical deductions and executed finite exact regressions; not a proof of H2 or Erdős #1052. Ledger 3603bc0a013ab53580d23e4bd3e139c7f0d87a85 read, along with successor-nonleaf-order-20261212 (a46035d1a2fa34328ad7a917080e8250d348cc09), signed-leaf-cofactor-20261212 (29225e0d82a05d7b85b336c18f8c4eea7ebc51f7), and inherited source-packet/rank results. Closest frontier predecessors: superquadratic-order-child-mass-20261211 (7cf511ed6d8218dbd9bb9367bca7571585137b7c), global-budget-20261204/EVEN.md (088bddf18727d773e4ab548749230b6ada8443eb), root-coefficient-mass-20261209. Prior exact official R2 source f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 retained; no fresh full tree/lease/notes audit. No alteration of official domain. New contributions: character constraint for positive prime signed successors, exclusion of the last prime-B_s alternative at minimum rank, and antichain rather than all-prime child capacity (stretched-exponential scale). Earlier core and rank certificates are inherited, not all independently rebuilt. No literature-wide priority claim.

## A. Last positive prime-sign alternative

Exact E: (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, a,e positive, P distinct ordinary odd primes outside 5. Unique ordinary supply gives disjoint finite descending forests. In odd e, 3 is supplied by the five-source, and every ordinary p other than3 is 1 mod3.

Assume a=2s, s=3 mod8, and the five-free signed half B_s=2^s+2^((s+1)/2)+1 is prime. Set m=(s-1)/2=3^k u, k>=1, gcd(u,6)=1, n0=3^k. Then B_s+1=2 Q(m), Q(t)=2^(2t)+2^t+1. By the inherited genuine successor packet factorization (successor-cyclotomic-charge-20261204), for q^j|u, q prime, A=Q(n0 q^j)/Q(n0 q^(j-1)) is a nonempty packet of distinct immediate ordinary children of B_s, each of exact order ord_p(2)=3 n0 q^j. The base packet Q(n0) has order3n0. No claim that B_s is always prime. k>=1 follows in the minimum-rank cores because if k=0 then 7 divides Q(m), contradicting parent(7)=13 and B_s>13.

NEW leaf obstruction: if a leaf p=2^h5^w-1 has odd order of 2 divisible by9, then w>0 and h>=3. For w=0 a Mersenne prime has prime order h. For h=2, p=3 mod8, so 2 is a quadratic nonresidue and its order even. For h=1 and w>0, primality forces w even (odd w gives a multiple of3 greater than3). Let r=ord_p(5). Since 2=5^(-w) mod p, ord_p(2)=r/gcd(r,w), and v3(r)<=v3(p-1)=v3(2(5^w-1))=1+v3(w) by LTE. Thus v3(ord_p(2))<=1, a contradiction. It follows that every leaf of A has p=3 mod4 and p=-1 mod5.

Define chi(p)=(-1)^((p-1)/2)*p mod5 for odd 5-units. This is multiplicative, and every allowed leaf has chi(p)=1. If q=3 mod4, the exponents n0 q^(j-1) and n0 q^j are odd with opposite residues modulo4; 2 raised to them is respectively 2 or3 mod5, in either order. Q at these exponents is respectively2 or3 mod5 in either order. The quotient A is -1 mod5, and A=1 mod4 since both Q values are 1 mod4. Hence chi(A)=4. Consequently the actual nonleaf children in this packet must satisfy

    product_(p nonleaf in A) chi(p) = 4 mod5.           (A1)

In particular each such prime-power layer consumes a distinct nonleaf child, not merely positive cross charge. Also if q=5 every layer consists entirely of nonleaves: 5 divides p-1, incompatible with w>0, and pure Mersenne leaf order is prime. These results require no bound on the number of roots or leaves.

## B. Exact application at inherited minimum rank

Inherit the literal odd-e H2, mandatory core/locks, source-free cutoff B=10^6 and prior minimum-rank structure from odd-rank-absolute-count-gap-20261211 and successor-nonleaf-order-20261212. At rank22 with parent(61)=487 or rank34 with parent(61)=1951: exactly two high nonleaf vertices, both true binary roots, one per signed half; a=2s with s prime, five forest entirely leaves; all other nonleaves <=B. The previous report excluded prime B_s in the 1951 branch and in the 487 negative branch; positive 487 remained only for n0=3, m=3u, u=3 mod4, gcd(u,6)=1, with 73 a direct nonleaf child of B_s. These prior deductions are inputs, not a new proof of the rank bound.

Since u=3 mod4, some prime q=3 mod4 divides u. Apply (A1) to j=1. All actual nonleaf children of A have order9q and labels <=B. Rebuild all eligible low trees by increasing primes p=1 mod6, using ordinary children from factorization of p+1, squarefree ordinary supply, no3, no opposite parent61, and exact mandatory parent locks. Require no repeated descendant. A candidate direct child of B_s>B must include every mandatory tree with which its tree intersects, since an ancestor of that child cannot be another low vertex. Intersection can be tested by leaf masks: a shared ordinary descendant entails a shared leaf. This only overestimates the possible direct-child sets, so it is safe. Two algorithms (SPF versus sieve+trial factoring, opposite child and order-factor traversal) independently enumerate 201/103 complete trees and 173/68 nonleaf frontier candidates (487/1951). Recheck the previous high-nonleaf abundance gap at both ranks with exact rational inequalities, retaining the inherited mandatory-core and rank hypotheses.

In 487 the only candidate nonleaf labels of exact order9q for q prime, q=3 mod4 are:

    q        p       chi(p)
    139      2503       2
    13367    240607     3
    25951    467119     1
    35527    639487     3
    44111    793999     1
    55511    999199     1

Each q has only the indicated candidate. Empty subset gives 1, and each singleton character differs from4. Thus (A1) fails for every possible q. For q not listed there is no possible nonleaf witness at all. This excludes the last positive prime B_s alternative in 487. The proof needs neither factorization of arbitrarily large successor values nor a numerical cutoff on s or e. Exact order table certified by modular exponentiation and factoring p-1. It follows, conditional on the previously established minimum-rank structure, that the five-free sign is composite in BOTH branches, and must have at least one actual mixed true leaf since there is only one nonleaf true root per sign. Not exclusion of the composite sign or either full rank class.

An exploratory modular factor scan for q=139,35527,44111,55511 found p=9527977 for q=44111, but no hit within k<=2e6 for the other three. This scan is not needed by the proof, and absence of hits is not an exclusion.

## C. Actual child antichain: both parities, quantitative even-e mass

Retain exact E, and use natural logarithms in this section. Put alpha=ln2, beta=ln5. R_5 is the set of true ordinary five-source roots; p+1=2^h5^w J_p, where J_p is product of immediate ordinary children. Do not confuse the maximum child label M_max below with the traditional M5=prod J_p. For e even every root has h=1 because ord_p(5) has 2-part at least4. For either parity, every root with w>0 has h=1 by QR5: p=-1 mod5 makes 5 a square, and even order forces p=1 mod4. For a root with h=1, writing e=kw+r, 0<=r<w, gives p | (2J_p)^k+5^r when w>0. Hence (2J_p)^k>5^w, so w^2<e ln(2J_p)/beta. For w=0 use the weak inequality. Therefore ln p < ln(2J_p)+sqrt(e beta ln(2J_p)). This remainder lemma is inherited.

NEW capacity: the set of all direct ordinary children of true roots is an antichain of the ordinary forest (no one is an ancestor of another). Unique incoming supply and the strict descending relation imply their descendant subtrees are disjoint. For any such child q<=T choose one descendant leaf l<=q; the leaves chosen for different children are distinct. Thus the number of direct children <=T is at most A(T), the number of possible smooth leaves 2^h5^w-1<=T, h>=1,w>=0, prime. No restriction on depth or on number of children.

Writing t=ln(T+1), elementary row counting gives A(T)<=t^2/(2 alpha beta)+t/alpha. Indeed sum over h>=1 of (1+(t-alpha h)/beta) for h<=t/alpha, comparing the second term with its integral. Sharper asymptotic: for w>=1, primality forces gcd(h,w)=1 and h+w odd. Count opposite-parity positive lattice pairs in alpha h+beta w<=t: t^2/(4 alpha beta)+O(t+1). Apply Mobius inversion over odd common divisors d (even d impossible), with error O(t log(t+2)); sum_{d odd} mu(d)/d^2=8/pi^2. Pure leaves w=0 cost O(t) additional pairs. Hence

    A(T) <= 2 t^2/(pi^2 alpha beta) + O(t log(t+2)).    (C1)

For a selected set R(T) of nonleaf h=1 roots all of whose immediate children are <=T, let m=#R(T), S=sum ln J_p. Distinctness and the antichain give m<=A(T), S<=A(T)ln T. By Cauchy and the remainder bound,

    sum_(p in R(T)) ln p <= S+m alpha+sqrt(e beta m(S+m alpha))
      <= A(T) [ln(2T)+sqrt(e beta ln(2T))].             (C2)

This replaces the earlier crude bound S<=theta(T), which counted ALL small primes rather than only actual antichain children. It is uniform in e,a and all forest sizes. Local packet version replaces e by exact half-order D=b*d and root set by the selected packet, e=b*u with b dyadic and u odd, d|u. Packet normalization ln Phi_(2d)(5^b)=V beta+O(1), V=b phi(d). Local true leaf mass is O(D/ln(D+1)): distinct leaf w are multiples of ord_D(5)>=ln(D+1)/beta, with w^2<D alpha/beta, or no leaves if 5|D. This is inherited. Elementary d/phi(d)=O(sqrt(ln(d+2))) for odd d (split primes at ln(d+2), sum 1/(q-1) on odd integers below cutoff and use omega(d)<=ln d/ln3 above), so leaf mass o(V). Summing packet leaf mass gives O(e/sqrt(ln e)) along e->infinity: small D<=e^(1/4) contribute O(e^(1/2)), larger D contribute O(V/sqrt(ln e)), sum V=e. No BCZ needed for this elementary version. Alternatively global leaf product divides gcd(2^e-1,5^e+1), hence ln product=o(e) by BCZ, as in prior work. All h=1 true leaves have w even since odd w would make p a composite multiple of3.

For even e the total ordinary true-root product is (5^e+1)/2, since 5^e+1=2 mod8 and ordinary supply is squarefree. Let M_max=max actual direct child label, default1. There must be at least one nonleaf root: all true leaves have 2^e=5^(-we)=1 mod p, so their product divides 2^e-1 and is smaller than (5^e+1)/2 for e>=2. The nonleaf root log mass exceeds e(beta-alpha)-alpha >3e/8 using 1/2<alpha<3/4, 3/2<beta<2. At T=M_max>=3, A(T)<=3t^2, ln(2T)<=2t. By (C2) the mass is <=6t^3+6 sqrt(e)t^(5/2). If t<=e^(1/5)/4 this is <=9e/32, contradiction. Thus the fully effective statement for ALL even e>=2 is

    M_max+1 > exp(e^(1/5)/4).                           (C3)

More sharply, for fixed c>0, T=exp(c e^(1/5)), (C1),(C2) and o(e) true-leaf mass show

    limsup (sum ln p over ALL true roots having all children <=T)/(e beta)
       <= min(1, c^(5/2)/(pi^2 alpha beta^(3/2)/2)).      (C4)

Let c_*=(pi^2 alpha beta^(3/2)/2)^(2/5)=2.175918... . This gives liminf ln M_max/e^(1/5)>=c_* along hypothetical even-e divergent families. For c<c_* at least 1-(c/c_*)^(5/2) of total logarithmic source mass needs a child exceeding T, asymptotically. For T=exp(o(e^(1/5))) nearly all mass does. Local packet version T=exp(c(V/sqrt D)^(2/5)) has the same normalized mass bound with denominator V beta because V/sqrt D->infinity and t^3/V=o(1). This improves earlier polynomial maximum-child estimates, not the product lower bounds themselves. No absolute bound on e or a.

For either parity, on roots with w>0 having all children <=T, ln p>=w beta, so the same method bounds their total five charge, including o(e) leaf charge. In odd e high-h zero-charge roots are not controlled. The even-e theorem applies also to the sibling 8|e; it does not exclude arbitrary large direct children.

## D. Verification and limits

Local exact scripts executed twice with identical outputs: check.py 429 lattice checks, 9600 synthetic forest antichain controls, 25200 remainder profiles/68 hits, 19 small even-source prime-factor controls, 1 exact constant check, 570 modular controls. No actual mixed leaf in the small even-source factor controls (count zero, not claimed otherwise). positive_successor_check.py independent SPF and sieve/trial paths agree on the six q options and their singleton/empty subset characters; 1000 LTE comparisons and 74 modular quotient checks. The tests check arithmetic and finite enumeration, not asymptotic proofs or actual H2 witnesses. Previous prime-sign exclusions, low mandatory cores, source-free bounds and rank structure remain cited premises. Neither H2 child nor original #1052 solved; no Lean/kernel/checker or official submission. No full official tree, lease, archive, or priority audit. Separate compact research records; no large ledger overwrite. Source: https://www.erdosproblems.com/1052 ; https://doi.org/10.1007/s00209-002-0449-z ; prior report paths above.
