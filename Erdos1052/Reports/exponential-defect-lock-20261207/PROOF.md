# Exponentially growing prefix defects: unconditional local locking and conditional termination (2026-12-07 JST)

Status M/C/O; exact assigned H2 remains OPEN. Original target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985. Both e parities and all literal filters retained. Start main a171dfad464c15cb64c91293a9c86ed9f7154474, ledger 975eba4300a9360ef5561981e0c96b222bfb23e6 (1383160 characters). Retrieved the entire ledger in connector context, reviewed the beginning, recent entries, heading inventory and targeted older entries, exact target, source pointer, workflow, verification, original bounded-defect proof 31fceefe3628f07b591b765a9352182f96145cb2 and fixed-e review 81061e1fe11597f7513e3deaf97919dbba710276. Also read unit-row-cut f2987287677d02df7a7a296767c2434f6689b90c, linear-binary-child-mass 641043489ffc62898a9be52ae992cc624d6b97bd, literature audit 140db5f45620d39012c9a2317920b06208f47f2c, and compared periodic-path, finite-sieve, prime-reuse, nested-prime-alphabet, private-charge, source-completion, derivative and prior defect records. Targeted review only, not an archive-wide reproof or worldwide priority claim.

## 1. State and theorem

For an exact balance E with a,e>=1 and finite distinct ordinary primes outside 2,5,
(2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.
The ordinary unique-supply condition yields two disjoint complete forests D2,D5, each ordinary row p+1=2^h5^w prod_child q, h>=1,w>=0. At fixed e, D5 is intrinsic, X=e-W(D5), Y=H(D5). Every bottom-up prefix S of the binary forest has
k=Y+H(S), K=X-W(S)>=0, R=product of current root labels,
delta=5^K R-2^k, a positive odd integer. At the final state k=a, delta=1.
Indeed telescope gives F(S)=2^H(S)5^W(S)/R, T=5^X/2^Y=(1+2^-a)F(D2), and delta=2^k(T/F(S)-1)>0.
A step consumes a subset of frontier roots, product Q, adds a new genuine prime p=2^h5^w Q-1 (outside 2,5), w<=K, updates k'=k+h,K'=K-w,R'=(R/Q)p, and
delta'=2^h delta-A, A=5^(K-w)R/Q.
All these identities are inherited, not claimed new.

**Theorem A (local locking, no global charge cap):** Fix real D>=1 (integer D suffices), d=ceil(log2 D), and let k>=256(d+1). In any genuine history satisfying the positive defect envelope delta<=D*2^(k/16) at every state in the segment under consideration:
(i) every transition has h<=k+1, and a pure unary transition h<=k;
(ii) no pure leaf can be added at such a state;
(iii) a pure unary update q -> 2^h q-1 requires q>2^(2k/5), and the product A=5^K*(product of other frontier roots) is <2^(2k'/5). Thus after the first pure unary update in a consecutive pure unary stretch, no competing root can be updated anywhere in that stretch. No bound on X,K,Y, number of roots or ordinary prime sizes is used for this local claim.

**Theorem B (finite history):** For any FIXED X>=0,Y>=1,D>=1, only finitely many admissible complete prime-forest histories from empty have 1<=delta<=D*2^(k/16) at EVERY prefix. Thus their endpoints have a computable uniform upper bound on k, in particular a for actual binary endpoints. No assumed leaf, width, branching, depth, vertex count or individual height bound. This strictly relaxes the former constant-defect termination hypothesis at the history level. It does NOT prove an envelope for actual H2 forests.

## 2. Local height and pure leaf exclusion

Set k0=256(d+1). For k>=k0, delta<=2^(d+k/16)<=2^k. In any allowed transition A<=5^K R=2^k+delta<=2^(k+1). If h>=k+2 then delta'>=2^h-2^(k+1)>=2^(h-1). The envelope at k+h gives 15h<=k+16(d+1). This contradicts h>=k+2 at k>=k0. Hence h<=k+1. For a pure unary row A=(2^k+delta)/q<=2^(k+1)/3<2^k, so h>=k+1 gives the same contradiction; h<=k.

For a pure leaf q=2^h-1>=3, h>=2,
delta'=q delta-2^k>0. Write k mod h = r. Since 2^k mod q=2^r, positivity implies delta'>=q-2^r>=2^(h-1)-1>=2^(h-2), and delta>2^(k-h). Thus delta*delta'>2^(k-2) (inherited pure-leaf inequality).
But the two envelopes and h<=k+1 yield delta*delta'<=2^(2d+(3k+1)/16). For k>=k0, 16(k-2)>32d+3k+1. Contradiction. No late pure leaves.

## 3. Cofactor inequality and permanent locking in a pure unary stretch

In a pure unary transition set C=5^K, B=product of all other frontier roots, A=CB. Then
A q=2^k+delta, A=2^h delta-delta'.
As h<=k, z=delta q-2^(k-h) is an integer. Multiplying the second relation by q gives 2^h z=delta+delta' q>0, so z>=1. Elimination also gives z A=delta^2+delta' 2^(k-h). Consequently
A<=delta^2+delta*delta' q.
The same cofactor identity was present in the constant-defect theorem; the growing-envelope estimate below is new.
With h<=k, both envelopes give
2^k<Aq<=2^(2d+3k/16)(q+1)q<=2^(2d+3k/16+1) q^2.
Writing x=log2 q, we obtain x>13k/32-d-1/2 >=2k/5, since k>=160d+80.

From 2^h delta>A>2^k/q, obtain h>15k/16-x-d and k'>31k/16-x-d. Meanwhile log2 A<=k+1-x. Thus
(2/5)k'-log2 A > -9k/40+3x/5-2d/5-1
> 3k/200-2d/5-1 >0
at k>=k0 (3k>80d+200). In particular every competing root s divides B<=A<2^(2k'/5), so fails the necessary eligibility inequality at the next state. The other labels stay fixed during any further update to q's ray, while k strictly increases. Induction excludes a competing update throughout the pure unary stretch. This proves Theorem A. It applies to every finite stretch regardless of whether the full history has bounded transfer or finishes at an exact source.

## 4. Eliminate infinite histories

Suppose a history is infinite with fixed X,Y,D. k increases by at least one per transition, so reaches k0. No further pure leaves after k0. Charged rows, including charged leaves, consume a unit of the total budget X, so there are only finitely many. Every merge of at least two frontier roots decreases their number; there are only finitely many leaf insertions to increase it. Hence after some finite stage every row is pure unary and k>=k0. Theorem A now locks the process to one ray. The fixed other-root product B and fixed K give A=5^K B, a positive odd integer. The ray satisfies
delta'=2^h delta-A.
If delta>A at any such state, then delta'-A>=2^h(delta-A), since 2^h>=2. After arbitrary further increases in k, delta_j>A+2^(k_j-k_start)(delta_start-A). This eventually exceeds D*2^(k_j/16), contradiction. So every defect on this infinite ray is an odd integer in [1,A].

For any successor delta', the predecessor and multiplier are uniquely determined:
h=v2(A+delta'), delta=(A+delta')/2^h,
because delta is odd. The graph on finitely many odd defects has indegree at most one (including the multiplier). An infinite walk in a finite directed graph of indegree <=1 must eventually follow a directed cycle: a repeated vertex gives a cycle, and no edge from outside can reenter a cycle. Leaving a cycle cannot yield an infinite walk without a later cycle, which cannot be entered from outside. Hence multipliers eventually repeat periodically. A full period acts on the actual root by f(t)=2^H t-b with H>=1,b positive. For an actual prime p at a period boundary, f is a permutation modulo p. Iterating from p mod p=0 eventually returns to 0 within p iterations. All actual labels strictly increase (q>=3,h>=1), so a later label greater than p is divisible by p, contradicting genuine primality. This inherits the one-ray modular-return mechanism but obtains the finite defect set from an exponentially growing envelope, not an assumed constant cap. No infinite history exists.

## 5. Effective finite branching

At a fixed state, only finitely many choices of root subset Q and 0<=w<=K. For each choice A is fixed. If 2^h>=2A, then delta'>=2^(h-1), so 15h<=k+16(d+1). Otherwise 2^h<2A. In either case h has an explicitly computable finite bound depending on the state and d. Primality, distinctness, and the envelope (for integer D, equivalently delta'^16<=D^16*2^(k+h)) are decidable by exact integer arithmetic. For real D use a larger integer bound. König's lemma now implies that the entire tree of allowed histories is finite. Breadth-first search over exactly these finitely branching choices terminates, and its maximum k bounds every endpoint. No prior finite cutoff on a is imposed.

## 6. Consequences and explicit missing step

For fixed admissible e, X,Y are fixed; define
P16(D2)= min over bottom-up orderings pi of max over prefixes S of delta(S)/2^(k(S)/16).
For every fixed D, there are finitely many actual exact endpoints with P16(D2)<=D. In any hypothetical infinite family at fixed e with a->infinity, P16(D2) tends to infinity (not merely has an unbounded subsequence). The same holds at bounded X because Y<3X gives finitely many integer X,Y; for this statement no independent bound on e is needed. More precisely finite binary histories and e bounded by the earlier fixed-X theorem imply finitely many full endpoints. The local locking and no-late-pure-leaf theorem itself holds even with unbounded global X. It excludes every low-defect pure unary stretch switching between distinct frontier roots after k0.

The signed branch already has unavoidable penultimate defect (1+(2^a+1)/p)/2 >=2^(a/2-1)-2^((a-2)/4)+1 for a=2s,s>=3 odd (prior theorem). Dividing by 2^((a-1)/16) still yields exponential growth. Thus a uniform P16 cap would itself exclude signed divergence; it is NOT automatic from terminal defect one. In general there is no derivation of a uniform P16 bound, X bound, or absolute a bound. Theorem B is a strictly broader conditional termination result and Theorem A an unconditional local arithmetic implication of its stated envelope. Both global H2 regimes remain open. No percentage increase or official submission.

## 7. Literature and verification

Subbarao-Warren (1966), DOI 10.4153/CMB-1966-018-4; Graham (1989), https://www.fq.math.ca/Scanned/27-4/graham.pdf; Wall (1975), DOI 10.4153/CMB-1975-021-9; Wall (1988), https://www.fq.math.ca/Scanned/26-4/wall.pdf; Maciejewski arXiv:2605.20475v2. Public index https://www.erdosproblems.com/1052 and Formal Conjectures retain OPEN. Reviewed prior literature audit incl. DeBoer, Goto access limitation, Hargrave v2 and the invalid p-1 divisibility inference in Maciejewski, not a complete re-reading of all primary papers. No unverified external claim used in the proof.

Executed V8 BigInt audit.mjs function twice with identical outputs: 4160 threshold profiles,1897 pure leaf profiles,5851 unary cofactor profiles,144 large synthetic unary/locking controls (overlap),231 predecessor controls,654 actual prefixes/651 edges across all bottom-up orders of three known E controls (2,1),(6,1),(18,4); 1,1,210 terminal orders respectively. Minimum integer envelope constants 1,3,1195. Actual controls outside H2; no new H2 witness. Synthetic profiles are NOT asserted genuine prime forests. Finite checks are not the proof. Audit commit fedf68a2605f52b994faf18d491e7a122d0f7186, blob f4630a3b41930e3b16af9283ebf1f174dccbeaa4; results commit 81f918de92c124fedcd3ca1fac879fffcb40bfb7, blob 8f27e3b790caf76f08bc90e30951ebbb097f6992; immutable readbacks exact. Local lean/lake unavailable, no new kernel/axiom/official checker verification. No assignment, lease, old-repo or automation changes.
