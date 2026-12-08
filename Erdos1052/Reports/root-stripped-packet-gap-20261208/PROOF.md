# Root-stripped packet gaps for odd binary exponents (2026-12-08 JST)

Status M/C/O: elementary mathematical reduction plus fully closed finite certificates of a local index bound. H2 and unrestricted fixed-e finiteness remain OPEN. This is not a proof of all possible charges. Exact target unchanged (Reports/protected-cyclotomic-cuts-20261208/TARGET_H2.txt, blob b9ea54b770ec502f2dc5884bfa3e4178546b9985). Start ledger a9713405d6acb4055912a6607e2ff1af3b66d228. Reviewed inventory of 3168 Erdos1052 files and targeted ledger/proofs rather than independently re-proving every file. Dependencies: Reports/direct-root-charge-20261207/PROOF.md (odd-a root parity); Reports/adaptive-forest-gap-20261203.md (adaptive next-label enumeration); Reports/primitive-radical-gap-20261204/PROOF.md (fixed rational limits); Reports/hierarchical-anchor-packing-20261208/PROOF.md (preceding charge packing); Reports/leaf-packet-attribution-20261205/PROOF.md; Reports/source-completion-review-20261207/FIXED_E.md. The new combination is to remove the necessarily charged true roots before applying a rational gap, yielding a bound on the exponent prime itself, not only a lower bound on the number of leaves. Not a priority claim for the entire literature.

## 1. Exact setting and statement

Assume (E): (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p, with positive a,e, distinct ordinary primes P excluding 2,5. Assume a>1 odd, 8 does not divide e. There is exactly one supplier for every ordinary prime. The singleton 3 is supplied by 2^a+1; hence all other ordinary vertices are 1 modulo 3, and e is even (otherwise 5^e+1 also supplies 3). There is no direct factor 5 in the binary source.

For squarefree d>1 dividing a, Q_d=Phi_(2d)(2), S_d its complete ordinary forest, R_d its true roots, c_d=sum_(p in S_d)v5(p+1), H_d=sum v2(p+1). Let q=min prime divisor of d, eps=mu(d)=(-1)^omega(d). The results are:
* eps=-1 and c_d<=4 imply q<2048. In particular this is a bound on the exponent prime itself when d=q.
* q>=2^60 implies c_d>=5 if eps=-1 and c_d>=6 if eps=+1. In fact the positive-sign c=2,5 cases already fail for q>=2^30.
* q>=2^60, eps=-1, c_d=5 imply the sum of v5(p+1) over true roots is exactly 1. Hence exactly one root has positive five-charge, equal to 1.

All statements are for arbitrary labels, branching, depth, other packet charges, and a,e satisfying the stated assumptions.

## 2. Removing roots and decreasing charge

The ordinary roots have exact ord_p(2)=2d: a smaller half-order divides d and would give repeated supply in a lower cyclotomic packet. Thus p_i>=2di+1 for sorted roots. Quadratic reciprocity for odd a gives (2/p)=(-1/p), so p=1 or 3 mod 8, with h=v2(p+1)=1 or 2 respectively. Since every ordinary child is 1 mod 3, h+w is odd for w=v5(p+1). Consequently w is odd precisely for roots 3 mod 8. Mobius inversion gives Q_d=3^(mu(d))=3 mod 8, since all odd exponents v>1 give 2^v+1=1 mod 8. The number of roots 3 mod 8 is odd. The total root charge J_d is therefore positive odd. This is the inherited direct-root-charge observation.

Remove all true roots to form B_d=S_d minus R_d. It is a downward-closed genuine forest, all labels 1 mod 3, and W(B_d)=c_d-J_d<=c_d-1. If c_d=5 and J_d>=3, W(B_d)<=2. No assumption on number of removed roots is made.

## 3. Exact targets and error bounds

Q_d/2^phi(d)=(3/2)^eps E_d, where E_d=prod_(v|d,v>1)(1+2^(-v))^mu(d/v). For s=2^(1-q), sum of the noninitial terms' absolute increments is at most s. Hence 1-s<=E_d<=1/(1-s), by the finite product inequality prod(1-x_i)>=1-sum x_i and (1+x)^(-1)>=1-x.

Cancellation Q_d F(S_d)=2^H_d 5^c_d gives F(S_d)=T/E_d, T=5^c/(2^z (3/2)^eps), z=phi(d)-H_d integer. Since singleton 3 is already in the binary base packet, and the five source includes 13->7 for e=2 mod 4 or 313->157->79 for e=4 mod 8, the strict upper bound on F(S_d) is V=39/32 or 939/640, respectively. Those five-side labels are forbidden in B_d. These factors follow from 5^2+1=2*13 and 5^4+1=2*313 and the complete ordinary successors.

For integer B>=11 and q>=2^B let rho=2^(-2B), delta=(B+1)/2^(B+1). Then s<=rho. Also the number r of roots is at most d, as Q_d<=2^d+1 and each ordinary factor is at least 3. Thus sum_(p in R_d)1/p<=H_r/(2d)<=(1+log2 d)/(2d)<=delta. The function (1+log2 d)/d decreases for d>=2^B. It follows from 1/F(R_d)>=1-sum 1/p and the bounds on E_d that
  1-rho <= T <= V/(1-rho),
  T(1-rho)(1-delta) <= F(B_d) <= T/(1-rho).
In particular the error from T is bounded by max(T(rho+delta),T rho/(1-rho)). For feasible T, 1/2<5^c/2^z<3, so 1<=z<=3c+1 (c>=1). The lattice has only finitely many targets for each c; all are checked by exact arithmetic.

## 4. All-size adaptive exclusion (proof of the enumeration bound)

Fix a forbidden label set and a budget K. Consider a genuine complete forest with all labels 1 mod 3, excluding 2,3,5, satisfying W<=K and F in [L,U], L>1. Traverse labels in increasing order; an already generated prefix is downward closed. Let its product be f<L, current frontier have r labels, charge used w. If p is the next label, the remaining vertices can be partitioned into ascending paths by choosing one remaining child at each vertex having a remaining child. A path begins either at a genuine new leaf or at a vertex with at least one child in the prefix. There are at most r starts of the latter kind, since each must consume a distinct prefix frontier root. There are at most K-w new mixed leaves. For pure new leaves, their labels are 2^h-1, h an odd prime, distinct h. All are at least p. Summing the geometric weights 2/(ell+1) over these odd h gives at most (8/3)/(p+1).

A path beginning at label t has product <=(t+1)/(t-1)=1/(1-2/(t+1)): successive labels satisfy t_next>=2t-1 and the upper bound telescopes. Summing the weights for all paths gives C/(p+1) with C=2r+2(K-w)+8/3. If C/(p+1)<1, the remaining product is at most 1/(1-C/(p+1)), so L<=f/(1-C/(p+1)) yields p+1<=CL/(L-f). If C/(p+1)>=1 the same bound is immediate. This is a derived next-label bound for ALL genuine completions, not an imposed search cutoff.

Every possible new label has form p=2^h5^v prod(child subset)-1 with h>=1, 0<=v<=K-w, h+v odd; the child subset comes from the current frontier. Enumerate all with prev<p<=floor(CL/(L-f))-1, exclude forbidden labels, discard any extension exceeding U. Trial division and strong probable-prime compositeness witnesses may reject composites; an unproven candidate is retained, not declared prime. If a prefix reaches [L,U] or a resource assertion fires, the certificate is NOT closed. If the finite traversal ends without either, every genuine forest in the interval has been excluded by induction on its increasing labels. The proof allows arbitrary size of the forest and uses no assumption that the traversal must terminate for all T,K.

## 5. Exact verification

audit.py runs both a Fraction DFS and an integer-cross-product BFS with independently organized subset/height enumeration (same safe composite-rejection routine). For each case it checks the lattice and that the error bound is smaller than eta=2^(-bits). All ten searches closed; both traversals agree on counts and maximum derived caps; neither resource assertion fired. Two runs gave byte-identical output.

|e class|eps|c|T|K|B|bits|states|trials|maxcap|
|--|--:|--:|--|--:|--:|--:|--:|--:|--:|
|2|-1|2|75/64|1|11|8|15|33|1498|
|4|-1|2|75/64|1|11|8|23|60|2139|
|4|-1|3|375/256|2|11|7|59|143|1664|
|2|1|2|25/24|1|30|24|164|630|321303156|
|4|1|2|25/24|1|30|24|159|622|321303156|
|4|1|3|125/96|2|60|50|6362|36832|4426155544322675|
|2|1|5|3125/3072|4|30|19|197|769|15857088|
|4|1|5|3125/3072|4|30|19|179|718|15857088|
|2|-1|5|9375/8192|2|60|50|1656|8684|4862205657288330|
|4|-1|5|9375/8192|2|60|50|1939|10141|4862205657288330|

Here e class 2 means e=2 mod4 and 4 means e=4 mod8. For eps=-1, B=11, c=1..4 the only feasible targets are the first three rows. For eps=+1, B=60, c=1..5 all feasible targets are covered by the positive-sign rows (some established already at B=30). The last two rows handle c=5, J_d>=3, so W(B_d)<=2. This proves all three claims in section 1. Reproduce: python audit.py > verification.jsonl. Local executed code SHA256 3acf2524646199e2bd6d4a89b83ef06dae88a7f73cb170825ea71c8e915469ec; output SHA256 87840a22ef346923c592c3e98a3e84f793d3a05760694f25b7112df9797bb8bc. No Lean/lake in local environment; no new kernel or official checker acceptance.

## 6. Consequence and limitations

Let X be total binary five-charge. If a has t>=1 distinct primes >=2^60, all their nonempty squarefree products are distinct divisor packets. There are 2^(t-1) with odd and 2^(t-1)-1 with positive even number of primes. Thus X>=11*2^(t-1)-6. Already X>=5 times the count of distinct prime divisors >=2048. These are explicit complementary inequalities, not improvements of older asymptotic polylog divisor estimates.

For arbitrary charges c>=5, the odd-sign q may remain unbounded (c=5 has J_d=1 for q>=2^60). Exploratory wider-charge intervals contained relaxed prefixes or reached resource limits; no assertion of general certificate termination. The root-stripping mechanism reduces K but does not itself prove a uniform gap for all rational targets. For a fixed squarefree core d0, the leading normalized factor is (Q_d0/2^phi(d0))^mu(d/d0), not generally (3/2)^eps; it may be used in a future finite-gap argument, but no general core theorem of termination is claimed. Even a, odd e, repeated exponent-prime factors, unbounded X and general fixed-e finiteness remain unresolved. The exact H2 goal is one absolute bound on a for both parities, not a bound depending on c. No completion-percent claim or official submission/role/lease changes.

Literature context: Subbarao–Warren, CMB 9 (1966) 147–153, doi:10.4153/CMB-1966-018-4; Graham, Fibonacci Quarterly 27 (1989) 317–321; Maciejewski arXiv:2605.20475v2 (bounded-range search, not unrestricted finiteness); public problem and collaboration status at https://www.erdosproblems.com/1052 and https://lefttosolve.com/. Recent special-case preprint results do not establish the assigned arbitrary-e H2. No exhaustive new literature reproof.
