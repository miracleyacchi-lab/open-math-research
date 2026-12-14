# Localized prime-power carry obstruction in binary-source forests

2026-12-15 JST. Paper-level theorem for arbitrary exponents, forest sizes, branching, and moving foreign hub primes. In contrast to a global bound involving the entire compressed forest, the new bound uses only vertices whose *complete descendant subtree* has dyadic height at most a linear function of the carry interval. No unconditional bound on a, X, or the local complexity is claimed. Not a solution of the assigned H2 or its R2 children; not Lean verified or officially submitted.

## 1. Exact setting

For a unitary perfect integer n, prod_{p^f||n}(p^f+1)=2n. It is even: otherwise 2-adic valuation forces exactly one prime-power factor, whose abundance is less than 2. Call 2 and the odd prime bases of exponent >=2 hubs. All other ordinary primes are odd, of exponent one. Each ordinary prime is supplied once, to exponent one, and ordinary edges from p to an ordinary divisor of p+1 are strictly decreasing. Thus every divisor Q of a hub source numerator has a disjoint complete ordinary forest (take its ordinary roots and their intrinsic descendants).

Let S be the finite set of odd hubs, and consider the binary source, or an odd quotient of its numerator. Write

    Q = D prod_{r root} p_r,
    p_v+1 = 2^h_v f_v prod_{q child} p_q,

where h_v>=1, f_v is a product of primes from S, and D is also such a product. Set H=sum h_v, M=D prod f_v and F=prod_v(1+1/p_v), so QF=2^H M. All ordinary labels and hence all leaf labels are distinct. Let H_v and M_v be the sum of dyadic heights and product of foreign row multipliers in the complete subtree T_v, including v. In a single-five solution, M=5^X for the full binary forest, H=a-Y, Y=floor(log2 5^X), as established in the preceding reports. At least two hub groups imply 2^Y<M<2^(Y+1).

For the full binary numerator Q=2^a+1, put I=a-H>=0 (there is at least one odd hub, so at least one input dyadic unit from outside). For a quotient Q=(2^(mt)+1)/(2^m+1), m>=1, t>1 odd, with mt dividing a with odd quotient, put N=m(t-1), I=N-H. Since Q<2^N and F<2, H<=N, hence I>=0. In this case 2^I <= (1+2^(-m))M <=3M/2, using F>=1. For the full source 2^I<M. In both cases 2^I+1<=3M.

## 2. A uniform weighted antichain generating function

Let C range over all vertex antichains in the ancestor partial order, including the empty antichain. Write
    H(C)=sum_{v in C} H_v,
    M(C)=prod_{v in C} M_v.
The cut subtrees are disjoint. Define the integer polynomial
    A(x)= M sum_C (-1)^|C| x^H(C)/M(C).                  (1)
This is the reversed own-dyadic-height polynomial: if P_v(z)=f_v z^h_v prod P_q(z)-1 and P_Q=D prod P_r, then A(x)=x^H P_Q(1/x). Inductively each term either continues through a row or cuts it, choosing -1 and dropping its complete subtree. This gives exactly (1), before collecting coefficients. In particular A(1/2)=2^(-H)Q.

For any real 0<s<1, put Lambda=prod_{r in S}(1-1/r)^(-1), with empty product 1. Then

    sum_C s^H(C)/M(C) <= exp(Lambda*s/(1-s)^2).          (A)

Proof: choose one child per nonleaf, partitioning the forest into disjoint ascending paths starting at distinct leaves. An antichain uses at most one vertex on each such path. If its leaf has row (h,f), the successive subtree heights increase by at least one and their foreign products are at least f. Hence the sum of s^H_v/M_v along this path is <=s^h/[f(1-s)]. Dropping compatibility restrictions between paths yields
    sum_C s^H(C)/M(C)
      <=prod_{leaves (h,f)} (1+s^h/[f(1-s)])
      <=exp(sum_{leaves (h,f)} s^h/[f(1-s)]).
Distinct leaves have distinct (h,f), since their labels equal 2^h f-1. Enlarge to every h>=1 and every S-smooth f; the sum of 1/f is Lambda. This proves (A).

This is a bound on the *weighted antichain expansion*, not merely a reciprocal-prime tail estimate. It is independent of H, M, L and tree depth for a fixed S. For single-five, Lambda=5/4 even if X is unbounded.

For d>=1 let T=3d+C0, where C0=32 ceil(Lambda); in the single-five case take C0=40 instead. Keep only vertices H_v<=T. They form a downward-closed forest (all descendants of a retained vertex are retained). Denote this local forest by F_T. Its subtree H_v,M_v are unchanged. Let A_T be the sum (1) restricted to antichains using only F_T, still with leading multiplier M (not with the smaller local multiplier). Every omitted antichain has H(C)>T. With s=2/3,

    2^d sum_{C omitted} 2^(-H(C))/M(C)
       <= exp(6 Lambda) (27/32)^d (3/4)^C0 < 1/2.      (B)

Indeed 2^(-k)=(3/4)^k (2/3)^k and apply (A). The last strict bound follows from ln(4/3)>1/4, giving exp(6 Lambda-C0/4)<=exp(-2) for the general choice, or exp(7.5-10)=exp(-2.5) in single-five. This uniform tail is the reason no restriction on the number or structure of omitted high vertices is needed.

## 3. Local compression, with independently moving modal heights

Use ANY selected-child path cover of F_T with L leaves/paths, including L=0 if empty. Fix an odd prime ell in S with Z=v_ell(M)>=1. On each path i choose a positive integer k_i such that ell does not divide 2^k_i-1. For ell=5 any odd height is permitted (also k=2 modulo 4). Choices are independent and need not be bounded.

Partition path i into maximal consecutive pure unary rows with h=k_i (foreign multiplier f=1 and exactly one ordinary child), and singleton rows for everything else. Let m_i be the number of these blocks, and P=product_i(1+m_i). Set

    B(x)=prod_{i=1}^L (1-x^k_i).

Empty products are one. The following norm uses only this *local* compressed forest:

    ||B A_T||_1 <= M 2^L P.                             (C)

Proof: an antichain chooses no vertex or a single block on each path. For a chosen constant pure unary run of length r, all vertices have the same M_v (no added foreign multiplier) and the subtree heights run in an arithmetic progression u,u+k_i,...,u+(r-1)k_i. Their ancestor relations to all vertices on other paths are identical: no run vertex has a second child. Thus compatibility between chosen blocks is independent of the position inside any selected run. The weighted polynomial sum over a run is x^u(1-x^(r k_i))/[M_v(1-x^k_i)]. A singleton contributes x^H_v/M_v; no choice contributes 1. Multiply each choice by its path factor 1-x^k_i. Its resulting coefficient norm is <=2, with the factor 1/M_v<=1 retained (if any). Signs are constant within a block choice; M divided by the product of selected M_v is an integer because the cut subtrees are disjoint. Summing over at most P block choices proves (C). In particular the bound is independent of the magnitudes k_i and lengths of runs. No polynomial identity with the source polynomial is assumed, only its value at 1/2.

## 4. Charge-cover thresholds

For 1<=j<=Z put m=ell^j in this section (not the exponent m in the odd quotient; below we use m0 for that exponent). Define the threshold

    delta_j=min { H(C): v_ell(M(C)) >= Z-j+1 },           (D)

with min(empty)=infinity. Every coefficient of A of degree strictly less than delta_j is divisible by ell^j, because every corresponding cut term in (1) is. If v_ell(D)>=j, delta_j=infinity because direct charge cannot be removed by any ordinary cut. No cancellation assumption is required.

For j=Z and positive row ell-charge, delta_Z is the least H_v of a row with positive own ell-charge. A cut covering a positive charge must contain an ancestor of such a vertex, whose H_v is at least that charged vertex's; equality is achieved by cutting that vertex.

For j=1, when v_ell(D)=0, the threshold has an exact geometric meaning. Take the positively ell-charged vertices that have no strictly positively ell-charged ancestor. Their subtrees are disjoint. Every cut removing all the ell-charge must cover all these subtrees, so delta_1 is the sum of their complete dyadic heights. This includes all pure descendants below each topmost charged row, not only the heights of the charged rows themselves.

## 5. Local carry theorem

Let R0=H for the full numerator, R0=H+m0 for the odd quotient with exponent m0. Choose ANY integer d with 1<=d<=min(R0,delta_j). Make the local forest and parameters from Sections 2 and 3 using this d, independently for each j,d. Let b=bitlength(ell^j)=floor(log2 ell^j)+1.

**Theorem (all sizes).**

    d < 25 b 4^L P M/ell^j.                            (E)

In particular for the single-five source or quotient, M=5^X_Q, ell=5, Z=X_Q,

    d < 25 bitlength(5^j) 4^L P 5^(X_Q-j).              (F)

Nothing on the right depends directly on the actual height of the omitted part of the forest, or on the sizes of the modal heights.

Proof. In the full case put J(x)=1, and in the odd quotient case J(x)=1+x^m0. Exact evaluation at one-half gives
    [J A](1/2)=2^I+2^(-R0).
For the quotient this uses (1+2^(-m0))Q=2^N+2^(-m0).
Set
    V(x)=B(x)[J(x) A(x)-2^I-x^R0]=(1-2x) R(x).
The quotient R is an integer polynomial: forward division by 1-2x gives integer coefficients by recursion, and the evaluation at 1/2 proves that it terminates. If V_k and r_n are their coefficients (zero outside their degree ranges), then
    r_n=sum_{k<=n} 2^(n-k)V_k = -sum_{k>n}2^(n-k)V_k. (2)

Split V as V_loc=B(J A_T-2^I-x^R0) plus E_tail=B J(A-A_T). By (C), ||J||_1<=2, and 2^I+1<=3M,
    ||V_loc||_1 <= M 2^L(2P+3).
For weighted norm ||G||_(1,1/2)=sum_k |G_k| 2^(-k),
    ||E_tail||_(1,1/2)
       <= 2^L (3/2) M sum_{C omitted} 2^(-H(C))/M(C).
Use (2) and sum n=0,...,d-1. For a fixed k, sum_{n<min(d,k)} 2^(n-k)<=1 and is also <=2^(d-k). Consequently (B) gives the *local* carry budget

    sum_{n=0}^{d-1}|r_n|
       <= ||V_loc||_1 + 2^d ||E_tail||_(1,1/2)
       <= K:=M 2^L(2P+4).                               (G)

For n<d, all coefficients through degree n of J A are divisible by ell^j, and the shifted high target x^R0 has not appeared. Therefore
    r_n == -2^(I+n) sum_{k<=n} B_k 2^(-k) (mod ell^j).   (3)
The inverse powers of 2 are legitimate modulo the odd modulus.

Let g=b(floor(4K/ell^j)+1). Sort the k_i in increasing order. Starting S0=0, include the next height while k_i<=S0+g, updating S0 by addition, and stop at the first failure. Then S0<=(2^L-1)g, and every omitted height exceeds S0+g. On the index interval n=S0,...,S0+g-1 the prefix sum of B in (3) equals the entire included product evaluated at 1/2, namely prod_included(1-2^(-k_i)). This is a unit modulo ell^j by the choice of heights. If d>=2^L g, the entire interval lies below d.

On such an interval r_n modulo ell^j is thus a nonzero unit multiplied by successive powers of 2. In every b consecutive terms at least one least absolute residue has absolute value >=ell^j/4. Otherwise each signed least representative has absolute value <ell^j/4 and doubles exactly at the next step (the doubled representative stays strictly within +/-ell^j/2); starting with an integer of absolute value >=1, after b-1 doublings it exceeds ell^j/4. This is impossible. The sum of |r_n| on g indices would therefore be >=(ell^j/4)(floor(4K/ell^j)+1)>K, contradicting (G).

So d<2^L g. Since P>=1 and M/ell^j>=1,
    2^L g <= b 2^L[4(M/ell^j)2^L(2P+4)+1]
           <=25 b 4^L P M/ell^j.
This proves (E), including the empty local forest. QED.

## 6. Consequences for all exponents in the single-five branch

For the full binary source X_Q=X, and H=a-Y. Direct 5-charge is c=v5(2^a+1). The following hold for every exact single-five solution, without the H2 residue filters.

(a) If c>=1, take j=c,d=H (H=0 is trivial). From (F),
    a-Y <25 bitlength(5^c) 4^L P 5^(X-c).
Here L,P refer to the entire forest (T>H). This particular full-height estimate can be weaker than the earlier bitlength-based global modal bound; it is not claimed as an improvement in that regime.

(b) If c=0, take j=1,d=delta_1 (which is <=H). It bounds the sum of all dyadic heights below the topmost positively charged rows, with complexity measured only below height 3 delta_1+40. Above that local cutoff the forest may have arbitrarily many vertices and arbitrary heights, branches and charges.

(c) Strongest local application: suppose some ordinary row has positive 5-charge, and let delta=delta_X be the minimum complete subtree height of any such row. If delta>=44 take d=floor((delta-41)/3)>=1. Then T=3d+40<delta, so the entire local forest is PURE (not even a descendant has a positive 5-charge). Apply (F) at j=X:
    d <25 bitlength(5^X) 4^L P,
and hence
    delta <75 bitlength(5^X) 4^L P+43.                  (H)
This is a linear-in-bitlength bound on the FIRST charged subtree height from *only a pure low-height prefix*. The forest above that prefix can grow without bound. The multiplicative factor 5^(X-j) has canceled, even when X is unbounded. In particular, for fixed X an escaping minimum charged subtree height forces unbounded pure-prefix complexity (either leaf count or block count). Even if X moves, delta/X->infinity forces that complexity to diverge.

One may choose arbitrary admissible local heights independently on each path to minimize P. When L is bounded, the estimate forces product_i(1+m_i) to grow at least linearly in delta/bitlength(5^X). This complements older GLOBAL modal bounds, which allow arbitrarily complicated rows far above the prefix to account for a large a. It does not rule out growth of this local complexity, or an infinite family with a bounded charged subtree and very large pure ancestors. The same argument applies to an odd quotient with its local transfer X_Q and R0=H+m0; exponents and mixed packet ranks are not fixed. Thresholds (D) and the carry theorem are valid for any foreign hub ell in the binary forest, not just 5.

## 7. Verification and limits

The exact standard-library regression checker tests weighted antichain expansion, local downward closure and tail estimate, run compression norm, full/quotient normalization, prime-power divisibility of low coefficients, the local carry budget, and the separated modal-height interval. Synthetic forests test algebra and combinatorics; they need not be prime forests. The actual local integer factorizations in the checker are additional arithmetic examples, not new unitary perfect integers. No finite exponent range is part of the proof.

Prior work consulted selectively: parity-carry-divisor-chain-20261215 (global parity norm and visible mod-5 degree), modal-compression-polynomial-20261215 (global sparse denominator bounds), packet-local-modal-charge-20261215 (local cyclotomic sparse bounds), asynchronous-sparse-convolution-20261213 (bounded-ray rational limit obstruction), pure-quotient-closure-20261209 (pure quotient classification), derivative-denominator-20261207 (charged root denominator), pure-forest-gap-20261209 (source-free pure gap), cumulative-path-cutoff-20261215 (cumulative antichain bound). The arithmetic norm, weighted generating function and local tail above are proved here; no external S-unit, order distribution or unproved conjecture used. No comprehensive world priority or full historical archive audit.

Official exact H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 (open on retrieval). Original: https://www.erdosproblems.com/1052 (direct retrieval unavailable this turn). Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317-322: https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf. Previous report bounds remain in place. Neither the unbounded-transfer branch nor the unrestricted binary escape branch is closed. No Lean/kernel verification, official PR or acceptance.

Completed replay: two byte-identical standard-library runs of check.py. Counts: 694 antichain polynomial comparisons; 2168 local compression and tail tests (455 nonzero omitted tails, 35 nontrivial constant runs); 1000 prime-power coefficient visibility tests; 751 full source and 417 odd quotient carry tests; 1800 prime-power doubling/prefix tests. Some tests overlap; these are not counts of distinct UPNs. Reproduce with python3 check.py. The public search index still labels Erdős 1052 open, but the direct problem page was blocked on this retrieval. 
