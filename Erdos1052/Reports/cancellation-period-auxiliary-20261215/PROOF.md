# Auxiliary-prime period amplification in exceptional exact cancellation
2026-12-15 JST. Exact single-five odd-a H2. Continuation of incomparable-repeat-cancellation-20261215. Pure binary repeat exact cancellation only; no global upper bound on X, a or e. All conclusions are necessary for an actual H2 solution with the specified marked repeated block, not for arbitrary prime chains.

## 1. Prior exact cancellation identity and denominator
Use the preceding report's notation: a is odd, the isolated binary root is 3; all other ordinary labels are distinct primes congruent to 1 mod 3. The ordinary source 2^a+1 is squarefree and 5-free. A pure repeated unary word has multipliers 2^{h_i}, h_i>=1 odd, total t=sum h_i, k>=2 copies. Its affine fixed point is U/G in lowest terms with 0<U<G, G | 2^t-1. The strict ancestor map is x -> A x-C, with A=2^{H_A}5^{W_A}J_A, J_A product of immediate side child labels (distinct primes). P is the product of all other true roots except the isolated 3. Prior exact cancellation gives:
  3P(AU-GC)=G, g0=G/(3P) | A,
  (A/g0)2^{kt}(Gq-U)=2^a,
  a=ell^alpha, alpha>=2, ell odd prime, s=a/ell,
  S=3P=2^s+1, r0=(2^a+1)/S prime, 2s|t, kt<a.
Since g0 is odd and A/g0 is a power of 2, g0=5^{W_A}J_A exactly. Therefore G=S*5^{W_A}J_A. Labels in J_A are distinct from all roots, 3,5, so gcd(S, g0)=1 and v3(G)=1. ell !=3 by squarefreeness and 3|a implies 9|2^a+1; ell !=5, since 5|a implies 11|2^a+1 (11 is forbidden as an ordinary root, 11=2 mod3). Write Gq-U=2^L with L=a-H_A-kt; L>=1 since H_A+kt<=H<a. In fact U<G since G>=S>1, theta<=1 and gcd(U,G)=1.

## 2. Actual word is a complete doubling orbit, with repeated phases
Let D_j be the representative of -2^{L+j} mod G in (0,G). At the initial row D_0=U. For a letter of height h, the normalized fixed-point phase advances x -> 2^h x-1. Along the cyclic word every intermediate row phase lies in (0,1): unwind a letter backward by (x+1)/2^h, which maps (0,1) into (0,1). Starting from 0<U/G<1 at the end of the word, all phases follow. Thus h is precisely the first doubling step at which the unwrapped phase exceeds 1, and all intermediate (before that step) phases are simple doublings. Equivalently, D_j follows doubling mod G; between row endpoints the residues are even; at each wrapped endpoint (and at j=0) the residue is odd. Actual row endpoints are therefore precisely the odd-residue phases. Their labels are y_j=(2^{L+j}+D_j)/G, from the affine recursion, and are distinct actual ordinary primes.

Let T=ord_G(2). Then T|t, the first two copies contain the full interval [0,2T], and actual homologous odd-residue phases j,j+T have label difference
   y_{j+T}-y_j=2^{L+j}(2^T-1)/G.
In particular j=0 supplies a difference divisible by 3. Since v3(G)=1, ord_9(2)=6 divides T. Also ord_S(2)=2s: the order divides 2s and any proper divisor d<=s would satisfy 0<2^d-1<S. Because ell !=3, 6s|T. By coprimality of S, 5^{W_A}, J_A, T is the lcm of the three component orders. The first two orders (2s, 4*5^{W_A-1} if W_A>=1, or 1) have no factor 3. Thus some side prime r|J_A satisfies 3|ord_r(2), in particular J_A>=7. Exact cancellation cannot occur along a completely unbranched strict ancestor path. G>=7(2^s+1).

## 3. Two-copy mod-5 rigidity for any k>=2
Odd heights are either 1 or 3 mod4, denoted A or B in this paragraph only. Actual prime labels are nonzero mod5; an output 4 mod5 would be followed by 5-divisibility of its row p+1, contrary to the pure unary rows, except the top endpoint. For transitions used below, the top output 4 is also impossible: both maps on nonzero inputs have outputs among 0,1,2,3. State graph (discard zero):
 A: 1->1, 2->3, 4->2; 3 forbidden.
 B: 1->2, 3->3, 4->1; 2 forbidden.
Any mixed word executable twice is exactly AB starting at 1 or BA starting at 4. Proof: start 2 or 3 cannot sustain mixed copies (after entering 3 only B is allowed, and any future A fails). Starting 1, after first B state 2 can only advance A to absorbing 3; so there are at most one additional A and only B thereafter. Since both letters recur in second copy, the first copy must end with its first B, which requires precisely one A in the word, giving AB. Starting 4 with A enters 2, so the next A (if legal) goes to 3 and another A in second copy fails. Starting 4 with B enters 1: any further B in first copy either ends at 2 where B at start of second copy fails, or goes to 3 where later A fails. Hence B followed by A^m with m=1 is the only mixed possibility.

But canonical residue G-2 occurs somewhere in the first period, since D_j runs through the negative power-of-two orbit; G>=9 implies G-2 and G-4 are both >G/2, giving two consecutive unit-height edges. The first two copies contain these edges even if the canonical run straddles the word boundary. Mixed AB or BA repeated twice has no adjacent A, so the word is unmixed and all A. There are at least four actual letters in two copies (at least two unit edges per cyclic word); starting in state 2,3,4 cannot sustain three A, so all labels are 1 mod5. Homologous start difference then gives 5^{W_A+1}|2^T-1. The order of 2 modulo 5^m is 4*5^{m-1} for m>=1, by ord_5(2)=4 and v5(2^{4d}-1)=1+v5(d) (binomial expansion/LTE). Therefore
                 12*s*5^{W_A} | T,
                 ell > 12*k*5^{W_A}.
For W_A>=1, a side prime supplies 5^{W_A}|ord_r(2) (S has 5-free order and 5^{W_A} has order with valuation W_A-1). In particular r>=2*5^{W_A}+1. Independently some side prime supplies v2(ord_r(2))>=2 when W_A=0.

## 4. Auxiliary-prime period lemma
Let m=floor(log2 G). The cyclic orbit contains the consecutive unit-height run from G-2 through G-2^m, of length r=m-1, since for i<m the residue G-2^i exceeds G/2. At its end G-2^m<G/2; thus r<T. Since G>=7S, m>=s+2, r>=s+1. Intersecting this cyclic run with the first period phase interval [0,T] splits it into at most two arcs. One arc has length >=ceil(r/2) and is wholly contained in that interval; its translation by T is also in the actual block. Both arcs consist entirely of actual ordinary prime labels (all endpoints have odd residues).

For an odd auxiliary prime p with ord_p(2)=p-1, on any unit run the successive labels are 1+2^j(y-1). If y !=1 mod p, within 2(p-1) consecutive steps at least two distinct labels are divisible by p. This is impossible for distinct primes. Consequently, when 4(p-1)<=s+1, each of the two homologous arcs must start at a label 1 mod p. Their difference gives
  v_p(2^T-1)>=v_p(G)+1; in particular p-1|T.
If p is itself forbidden as a label, a single complete order suffices, hence the threshold improves to 2(p-1)<=s+1. This is a genuine arithmetic restriction on the least period, not an assumption that auxiliary p occurs in G or an appeal to Artin's conjecture.

## 5. Finite bootstrap to a huge necessary lower bound on ell
Section 3 implies ell>24, hence ell>=29 and s>=ell. The auxiliary primes 11 and 13 have 2 as a primitive root (ord 10,12) and are forbidden as actual labels (11=2 mod3, 13=3 mod5). Their improved thresholds hold, so 60|T. Since ell>=29, gcd(s,60)=1, hence 60s|T, ell>120.

For N>=13 define B_N=lcm(60, {p-1 : p odd prime <=N, ord_p(2)=p-1}). If ell>4(N-1), the section 4 thresholds hold for all such primes, s>=ell, and gcd(B_N,s)=1 as ell>p-1. Thus s B_N|T and ell>k B_N>=2 B_N. The finite reproducible sieve verifies bootstrap thresholds for N=31,630,1000000 (with exact SPF and independent SymPy factorization). Numerical results in check.log. No distribution theorem on primitive-root primes is presumed. This excludes ALL exact cancellations with ell at most 2 B_1000000 (not just those in a finite enumeration of a, q or forests). It supplies a lower, not upper, bound on a surviving exponent prime.

Another fully general subcase: if alpha>=3 and 2 is a primitive root modulo ell, then s>=ell^2 ensures 4(ell-1)<=s+1. Section 4 gives ell-1|T, and s|T with gcd(s,ell-1)=1. Thus 2T>=2s(ell-1)>a, contradicting kT<=kt<a. This subcase is excluded for every such ell, without a prime size cutoff. No assumption that all ell have that property.

## 6. Limitations and antecedents
- Exact cancellation classification, immutable: https://github.com/miracleyacchi-lab/open-math-research/blob/8913f88db8c8850eb11d2969cac2aef10555689d/Erdos1052/Reports/incomparable-repeat-cancellation-20261215/PROOF.md
- Prior finite mod-5 transition graph: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/signclass-pair-sieve-20261213
- Prior canonical orbit run: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/mantissa-cycle-sieve-20261213
- Related period traps: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/bourgain-projected-orbits-20261213
- Related primitive-prime filters in differing exact-return context: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/multicore-exact-return-20261210
The increment here is the denominator tied to actual side branches, all k>=2 mod-5 rigidity in the presence of arbitrary ancestors, the auxiliary-prime bootstrap on the remaining exponent-prime axis, and the alpha>=3 primitive-root exclusion. Prior project overlap review targeted, not exhaustive. Remaining: ell beyond the finite lower bound, including possible alpha=2 and nonprimitive ell; even total exclusion of this exceptional cancellation would not alone bound X, a, e because unbounded irregular branches are not controlled. No complete H2 proof, no Lean verification or official submission. Finite checks only support graph/canonical-orbit and exact sieve arithmetic; proofs of universal implications are algebraic.
