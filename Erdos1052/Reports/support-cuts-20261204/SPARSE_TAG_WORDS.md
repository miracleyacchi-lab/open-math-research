# Independent unary words calibrated by sparse binary factors

**Theorem.** Fix a finite five-source forest pattern. Its unchanged rows have the rules \(z=2^h5^w\prod_j z_j-1\) with fixed \(h\ge1,w\ge0\); fixed complete tips are also allowed. At designated slots place words of finitely many types \(i\). Types may repeat, occur above forks, or occur inside each other. Distinct types may have independent letters, lengths and total charges. Each occurrence of type \(i\) uses the affine map of its word
\[
 z\mapsto M_i z-U_i,\qquad M_i=2^{H_i}5^{W_i},\quad 0\le U_i<M_i .
\]
For every type used on this source assume a fixed ordinary tip \(b_i\ge3\) at which this map takes the value \(T_i=M_i b_i-U_i\ge3\). It may, for example, be a binary source root obtained by placing the same word immediately above \(b_i\).

Suppose fixed integers \(d,L\ge1\) suffice to express **every \(dT_i\) as a sum of at most \(L\) signed powers of 2**. The exponents and signs may vary between realizations. Ordinary labels in a realized forest are integers at least 3. With the exact source equation \(C\prod_{\rm roots}z=1+5^e\) and fixed positive integer \(C\ge2\) (normally 2), the exponent \(e\) and every word used on the five source are bounded. If the binary side also consists only of fixed rules and occurrences of these word types, only finitely many exact H2 solutions realize the joint template.

**Proof.** Suppose \(e\to\infty\). Pass to a subsequence on which each \(W_i\) is fixed or tends to infinity. Call the latter index set \(J\). Rewrite the map of each word as
\[
                 z\mapsto T_i+2^{H_i}5^{W_i}(z-b_i).
\]
Expand the exact five-source equation, including the representations of every \(T_i\). After taking a subsequence the number of terms, their signs and rational coefficients are fixed. Every nonzero term belongs to a fixed finite-rank multiplicative group of rationals. All explicit \(5^{W_i}\) have **nonnegative powers**. Terms containing any such factor for \(i\in J\) have 5-adic valuation tending to infinity, as does the distinguished term \(5^e\). All other individual expanded terms have bounded 5-adic valuation. The sums \(T_i\) themselves need no valuation bound.

Partition every vanishing sum into minimal vanishing blocks, and take a subsequence with fixed partition. By the finite-rank unit equation theorem, each block has only finitely many possible projective ratios. Two terms with unbounded difference of 5-adic valuations cannot share a block on an infinite subsequence. Hence the sum of the bounded-valuation terms vanishes separately. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04)

This bounded-valuation sum is obtained by deleting \(5^e\) and replacing every \(5^{W_i}\), \(i\in J\), by zero **in the rewritten maps**, retaining the true values \(T_i\). An affected map now returns \(T_i\ge3\), independently of its input. Unaffected words still send positive integers to positive integers since \(M_i z-U_i\ge1\) for \(z\ge1\). Every fixed branching row also preserves positivity. Hence the truncated equality would read \(C\prod z_{\rm truncated}=1\), although its left side is at least 2. This includes \(J=\varnothing\). Bounded \(e\) bounds every root and every ordinary descendant, since actual parents dominate their children. An occurrence with child \(z\ge3\) has top at least \(M_i(z-1)+1\); hence all \(M_i\), lengths and letters are bounded.

The same argument permits uniformly bounded-length sums of elements of a fixed finitely generated subgroup of \(\mathbb Q^*\) with bounded 5-adic valuations of **individual summands**, and finitely many rational coefficients. It uses no assumption on the ratio of the charges of different words, or even the five-budget identity for \(e\).

## Two sources of eligible tags

* For \(a=2s\) with \(s\) odd the two positive coprime factors of \(2^a+1\) are \(2^s+1-2^{(s+1)/2}\) and \(2^s+1+2^{(s+1)/2}\). If each is a fixed integer cofactor times one tagged root, the five side may use the two independent words with any fixed repetition and branching pattern. Bounded cofactors also suffice by a finite partition.
* For fixed odd \(g\mid a\), \(2^a+1=\prod_{j\mid g}\Phi_{2j}(2^{a/g})\). Each named factor is a fixed polynomial in a power of 2. Any fixed number of these factors, each with one tagged root after a bounded cofactor, supply eligible independent types.

Thus in a sequence with a fixed five scaffold, a matching calibration for every used word and \(e\to\infty\), the maximum signed binary weight of the \(dT_i\) must diverge for each fixed \(d\). No argument currently ensures that every H2 path has a sparse tag or that a bounded number of word types suffice. The [single-word theorem](SINGLE_WORD.md) instead permits a dense tag and assumes a word is common to both sources. The [earlier affine-ray separation proof](../../Research/2026-12-03/affine-ray-separation/README.md) compares multiplier offsets and affine errors; independent tags do not require those charge comparisons.

In Wall's example \(a=18,e=4\), \(2^{18}+1=(513-32)(513+32)=481\cdot545=(37\cdot13)(109\cdot5)\). The genuine letter \((1,0)\) sends the fixed tips \(7,157\) to \(13,313\); the five equation is \(2\cdot313=1+5^4\). [Integer and nested-word controls](verify_sparse_words.py). The unit equation theorem and the infinite-sequence argument are paper proofs.

[Extension to ratios of sparse expressions and automatic assignment of growing binary packets](SPARSE_PACKET_FACTORS.md). [Lean 4.33.1 recursive pruning and positivity](SparseTag.lean). The minimal vanishing-block technique appeared already in the [critical-residue analysis](../../Research/2026-12-03/critical-residue/README.md); its use here is the valuation separation after calibrating independent maps.
