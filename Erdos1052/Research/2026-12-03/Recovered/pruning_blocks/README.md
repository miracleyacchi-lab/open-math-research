# Erdős 1052 — dominant pruning blocks and an equivalent all-parity finiteness criterion

2026-12-03 JST. M = mathematical proof; C = executed arithmetic regression; P = uncompiled Lean candidate; O = open. **Original H2 remains unproved.** No GitHub communication or repository mutation. The main result is an exact equivalence with uniform boundedness of a *minimal vanishing block* of selected binary-source expansions. It is not a proof that the block lengths are bounded.

## 0. Scope and provenance

The unchanged ID is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Historical official path `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.lean`; historical parent blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`, target blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623` at `2e097d213e8b7e4447bcde38f84bdfc2da48dc40`. The source files are not present; the reconstructed displayed type is preserved in target_from_log.txt. Previously reported mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1). No fresh parent, checker or ledger verification; novelty is relative to accessible materials. In particular use prior exact normalization K05/K06, not a newly checked Lean bridge.

Assume positive a,e and a finite set P of distinct ordinary primes other than 2,5 satisfying

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1) 5^e prod_P p.      (E)

All ordinary primes have exactly one supplier, because the exponent of each ordinary prime on the right of (E) is one. Every ordinary child of a node is smaller than the node. Thus the complete ordinary source forests D2 and D5 are disjoint and exhaust P. For each vertex p define multiplier m_p=2^h_p 5^t_p via p=m_p prod(children)-1, h_p>=1,t_p>=0. Let c=v5(2^a+1), X=c+sum_D2 t, Y=sum_D5 h, F(S)=prod_S(1+1/p). The exact ratios are

    F(P)=2/[(1+2^-a)(1+5^-e)],
    F(D2)=5^X/[2^Y(1+2^-a)],
    F(D5)=2^(Y+1)/[5^X(1+5^-e)].

In particular X>=1 (otherwise F(D2)<1), Y=floor(log2(5^X))>=1, Y<=a, X<=e. Source scalars are 5^c and 2 respectively (5^e+1 has v2=1). All proofs below hold on this exact-balance domain, which is stronger in scope than restricting to the parent congruence exclusions.

## 1. M — exact pruning expansion and dominant top term

Choose one source b^E+1 (b=2,E=a or b=5,E=e). We may retain an entire ordinary subtree at its actual root value q rather than expand it, treating q as a fixed scalar terminal. For this report either retain no subtree or retain one specified subtree. Active vertices V are all the other vertices. Let C be the source scalar. For an active vertex p let M_p be the product of all active multipliers in its subtree, multiplied by any retained terminal label inside that subtree. Recursively M_p=m_p prod(M_child), where the value for a retained terminal is its root label q. Telescoping gives M_p = p F(active vertices in its subtree), so M_p>=p. The top term T=C prod(all active multipliers) prod(retained labels) satisfies T=(b^E+1)F(V). If a retained root is an actual source root, its factor occurs in every forest term.

Expand the identity using the equation p=m_p prod(children)-1 at every active vertex. A cut set A is an antichain of active vertices for the ancestor order. The term indexed by A is

    t_A=(-1)^|A| T / prod_{p in A} M_p.                       (1)

This follows by induction: either expand a vertex's multiplier and all its child subtrees, or choose its -1 and discard its whole subtree. For a collection of roots take the product of their expansions. Distinct cut sets are kept as DISTINCT indexed terms even if their integer values coincide. The empty cut is T>0. Every term is a nonzero signed integer, and sum_A t_A=b^E+1. If no active vertices, only the empty cut occurs; this degeneracy is allowed.

Since all M_p>=p>1,

    sum_A |t_A|/T = sum_antichains prod(1/M_p)
      <= prod_{p in V}(1+1/M_p) <= F(V).                    (2)

Crucially (E) gives F(V)<=F(P)<2/(1+b^-E). Write z=b^E. Then

    T - sum_{A nonempty}|t_A|
       >= T(2-F(V))
       = F(V)(z+1)(2-F(V)) > 2F(V)>=2.                     (3)

This is not a numerical heuristic. It works for arbitrarily large forests, arbitrary multiplier sizes, all source parities, and after any indicated retention. In particular in the indexed zero-sum relation

    sum_A t_A - b^E - 1 = 0,                                (4)

ANY vanishing subcollection containing T must also contain the separate term -b^E: if it omitted it, the absolute sum of every other available term (including the source constant -1) would be strictly less than T by (3).

Define the top-block length ell of this expansion to be the minimum cardinality of a vanishing subcollection of (4) containing the empty-cut term. Such a block exists because the whole relation vanishes. A shortest block has no proper nonempty zero-sum subcollection: if that subcollection contains the top term, use it; otherwise remove it. Thus a shortest block is nondegenerate in the sense needed for S-unit finiteness. This explicitly handles cancellation/degenerate subsums, rather than treating the entire expansion as nondegenerate.

## 2. M — fixed finite length and S-unit finiteness

Use the nondegenerate S-unit theorem of Evertse, Schlickewei and Schmidt (Ann. of Math. 155 (2002), 807–836, DOI 10.2307/3062133). For a FIXED finite prime set S and fixed bound B on the number of terms, a nondegenerate zero-sum relation of signed S-units has only finitely many proportional tuples: divide by the top term to obtain sum of at most B-1 signed S-units =1 with no zero subsum. Take the finite union over lengths. In particular the positive absolute normalized ratios range over a finite set and are bounded away from zero by a positive constant depending on S and B. The theorem is a finiteness/counting theorem, NOT an effective numerical height bound used here. It is not assumed to be already formalized in the pinned mathlib.

All terms of an unretained expansion are S-units with S={2,5}; if one fixed ordinary terminal q is retained, S={2,5,q}. By Section 1, a shortest block contains -b^E. If it also contains -1, the quotient of their normalized values is b^E, so fixed S and bounded ell force E bounded, even if the total forest size and every other exponent are unbounded.

Without retention the ratio T/b^E is exactly 5^X/2^Y for b=2, and 2^(Y+1)/5^X for b=5, by telescoping and (E). Bounded ell forces that ratio into a finite set. Its unique prime factorization bounds X and Y. This holds for EITHER source alone; hence any X_j->infinity forces BOTH unretained top-block lengths to tend to infinity, not just their maximum.

If a fixed integer d>1 divides every forest term and d does not divide b^E, then a block containing -b^E must contain -1 as well: otherwise its forest terms sum to b^E, impossible modulo d. This includes the five-source scalar 2, the binary-source scalar 5^c when c>0, and any retained ordinary source root q. Consequently bounded unretained five-source ell bounds e AND X, with no restriction on D2. When a=2 mod4, c>=1, so bounded unretained binary-source ell bounds a directly, with no assumption on X or D5. For odd a, 3 is a binary source root. Retain it as constant, use fixed S={2,3,5}, and obtain the same implication for this expansion. No assumption that the unretained block length controls the retained one is made.

## 3. M — high-dyadic parity without an a priori bound on the anchor prime

Suppose 4|a. Write a=2^k u, u odd,k>=2. The source 2^a+1 is 2 modulo 3 and 2 modulo 5. Since its ordinary factorization is squarefree, there is at least one ordinary root r congruent to 2 modulo 3. Any such root supplies the ordinary prime 3, so unique supply forces EXACTLY one such r. It is the direct parent of the leaf 3. Moreover 2^(2^k)+1 divides the source and is 2 modulo 3, so r divides this Fermat factor. In particular ord_r(2)=2^(k+1), hence 2^(k+1)|r-1.

First retain just the subtree at 3, and denote the top-block length by ell_3. The retained scalar is 3, so the fixed prime set is {2,3,5}, independent of r. Suppose ell_3<=B. If the shortest block contains -1, Section 2 bounds a and thus r. Otherwise its forest terms sum to 2^a, nonzero modulo 3. Every expanded term whose cut set does NOT contain r is divisible by 3: r is a source root, and the only active ancestor of the retained terminal 3 is r. Thus some cut set A in the block contains r. From (1), |t_A|/T=1/prod_{p in A}M_p<=1/M_r<=1/r. The fixed-set S-unit theorem gives a positive uniform lower bound d_B for all normalized ratios in blocks of length <=B. Hence r<=1/d_B. Therefore bounded ell_3 alone bounds r and k (whether or not the source constant is included), without a bound on X, vertex count, or other prime labels.

Now consider a SECOND expansion retaining the whole subtree at r, with length ell_r. If ell_3<=B and ell_r<=B, r belongs to a finite set by the first step, so the allowed prime set for the second expansion can be fixed once and for all by adjoining that finite set to {2,5}. Every forest term in that expansion is divisible by r, while 2^a is not. Hence the source constant -1 must be in its top block. S-unit finiteness gives a bound on a. This avoids illegally applying S-unit finiteness with a varying prime set {2,5,r}: the first step is essential. It also avoids requiring the two shortest blocks to be the same.

## 4. M — exact all-parity equivalence, not a completed proof

Define the binary complexity L(a) from the unique complete binary forest of a solution:

* a=2 modulo 4: unretained ell;
* a odd: ell for retention at 3;
* 4|a: max(ell_3,ell_r) of the two expansions just defined.

For each fixed integer B there exists A(B) such that EVERY exact balance (E) with L(a)<=B has a<=A(B). Proof: the three exhaustive branches above; take the maximum of their finite caps. Conversely, if a<=A, the binary source has only finitely many possibilities and its ordinary closure is deterministic (recursive factorization of p+1, with the same ordinary primes excluded). Thus there are only finitely many binary expansions and L(a) is uniformly bounded. So the official H2, on its unchanged full hypothesis set, is equivalent to uniform boundedness of this specific complexity. No numerical A(B) is claimed. In particular every hypothetical divergent a_j sequence must have L(a_j)->infinity, without any divisibility relation between the exponents. This reduction is more general than a bound on number of vertices: even a huge forest may have a short top block, and the proof applies to that situation.

As a corollary, a fixed uniform bound on |D2| alone, without bounding X, |D5|, or e, suffices to bound a: the number of cut antichains in any expansion is <=2^|D2|, so L<=2^|D2|+2. A fixed bound on |D5| alone similarly gives e and X bounded, but NOT a bounded by this argument. Do not count these corollaries as a proof of the missing uniform forest bound. No assumption on total P was made.

For bounded X the earlier fixed-X result already bounds e; the new equivalence identifies a different exact residual, namely unbounded minimal top-block complexity, even after retaining the specified anchors. For X->infinity both unretained lengths must tend to infinity, and the all-parity equivalence gives the same residual for binary L. Neither regime is excluded in general. The central obligation is to exploit the actual antichain structure and prime-supply constraints to bound L, or find another unconditional route. A mere lower bound on L is not a proof of H2.

## 5. M/C — failure of tempting shortcuts, explicit relaxed witnesses

The rank-two group, dominance (3), and the scalar 5 divisibility alone do not imply a bounded block length. For m>=1 put a=4m+2 and T=5*2^(a-2). Exactly

    T = 2^a + 1 + 5 sum_{j=0}^{m-1}(2^(4j)+2^(4j+1)).       (5)

Indeed 5*3*sum 16^j=16^m-1. In the zero-sum relation all terms other than T are negative, so it is nondegenerate and its unique minimal block has length 2m+3. It has fixed top ratio 5/4 (X=1,Y=2), both source terms, and dominance margin, but no claimed actual pruning forest. For a varying X choose Y=floor(log2(5^X)), a=4 floor((Y+4)/4)+2>Y, T=2^(a-Y)5^X. Then 2^a+1<T<2^(a+1), and T-2^a-1 is a positive multiple of 5. Its quotient by 5 can be expanded into binary digits to obtain an analogous one-positive-term relation with X->infinity. Thus abstract S-unit relations cannot replace real source forests. This does not refute H2 or the equivalence.

Actual source expansions can be degenerate: for a=18 with root set {13,37,109}, scalar 5, retain 7, the 24 forest terms plus two source terms admit an 11-term vanishing top block (see witnesses.txt). This source occurs in the known e=4 unitary perfect number, outside H2. A relaxed prime-labelled forest retaining 3 also shows that the block need not contain -1 if no common scalar/root divisor is retained; it can instead contain a cut at r, as predicted by Section 3. Hence one cannot skip the block selection or the first anchor argument.

## 6. C/P — execution and formalization status

Two independent exact Python implementations executed. audit.py uses trial division, recursive convolution of indexed cuts and dynamic half-sum tables; verify.py uses sieve factorization, bottom-up subtree masses and exhaustive antichain masks, direct half-mask subset sums, integer cross-products. The results match exactly. 322 forest/retention cases (34 from actual small sources; other 288 prime-labelled relaxed forests), 1,844 indexed terms and 865 active-node occurrences; 319 dominance tests, 314 shortest-block checks (79 genuinely proper blocks), 24 retained-3 anchor checks (one forces an anchor cut instead of the constant). No true high-dyadic exact source example was found in these small cases; the anchor regression is on relaxed prime-labelled forests. 512 abstract S-unit relations reproduce the negative diagnostics. These are regressions only; the universal expansion and dominance, S-unit inference and parity arguments are the paper proofs. Neither implementation claims to enumerate all H2 solutions or prove the cited S-unit theorem.

PruningBlockArithmetic.lean contains five auxiliary arithmetic candidates, with #print axioms commands. The full tree expansion, finite-group S-unit theorem, block extraction, and original H2 connection are not formalized. No new axioms or placeholders are inserted to emulate ESS. Lean/Lake/Elan are absent in this runtime; no compilation, no new kernel acceptance, no axiom audit, no official checker. The recovered original type is not authenticated against the parent file. This is NOT the official one-file submission. UCRT64.md describes non-destructive offline checks. The original assignment, lease and execution frequency are unchanged. No GitHub operation performed, no progress percentage increased.

## Sources and next step

- Evertse, Schlickewei, Schmidt, *Linear equations in variables which lie in a multiplicative group*, Ann. of Math. 155 (2002), 807–836, https://annals.math.princeton.edu/2002/155-3/p04 (nondegenerate solution finiteness, verified abstract; no effective height bound inferred from count).
- Previous local reports `erdos1052_persistent_core_20261203.zip`, `erdos1052_cyclotomic_charge_20261203.zip`, `erdos1052_valuation_skeleton_20261203.zip`, and the other ZIPs in prior_integrity.txt. Earlier fixed-X finiteness of e and exact forests are inherited, not recounted. Full novelty comparison with unmounted research is unavailable.
- Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322 (prior closure technique). The squarefree classification does not apply to the current H2 with repeated factor 5.

Next priority: prove a uniform bound on the necessary top block complexity from its actual indexed pruning coefficients, or develop a different global contradiction. In particular the examples in Section 5 exclude the shortcut through rank and dominance alone; do not expand finite local congruence sieves or assume fixed block size as an established hypothesis of H2.
