# Two distinguished cancellation blocks suffice for the binary exponent (2026-12-15 JST)

This supplement strengthens the localization in PROOF.md: do not assume a bound on M2, on total expansion terms, or on any charge. Instead the following two particular minimal S-unit blocks have a direct necessary growth property. This is not a proof that their lengths are bounded, and no official node is closed.

## A. High dyadic valuation: the base target block

Use exact single-five E. Write t=v2(a), b=2^t. For t>=2, F=2^b+1 divides 2^a+1, is coprime to 5, squarefree in ordinary primes, and 2 mod3. Every root of this base packet has order 2b modulo itself and is >=2b+1. Some root s is 2 mod3 and supplies 3; exact ordinary multiplicity forces 3 to be its child, with no children of its own. Remove the leaf 3 from the base forest, multiply the local smooth multiplier at s by 3, and retain all other ordinary labels unchanged. This enlarges the fixed S-unit alphabet to {2,3,5}. Every actual multiplier is still positive even. The product of the modified root labels is F; its abundance is <2.

For any modified complete subtree T set D(T)=product of its local multipliers, which equals root-label times its abundance. Let A' be D of the whole modified forest and D_s that of the distinguished tree. Thus A'<2F and D_s>=s+1>=2b+2.

Expand each modified tree, optionally compressing every unit-multiplier-two unary stretch of length ell using 1-2^(ell+1)+2^ell A_v prod(child expressions). When ell=0 use the two-term expression -1+A_v prod(child expressions). By induction EVERY individual term's absolute value is at most D of the expanded subtree: the constant terms have magnitude at most 2^(ell+1)<=2^ell A_v, and the multiplication terms satisfy the induction. In the distinguished root s, ell=0 because it is a true root, and its multiplier contains 3. Thus every term of the full root product that is NOT divisible by 3 must use the constant -1 at s. Every such term x has |x|<=A'/D_s.

Subtract 1 and 2^b from the expansion. In ANY minimal vanishing block containing the indexed -2^b, at least one forest term x is not divisible by 3. Otherwise the block has residue -1 or -2 mod3, because b is even and its only other possible target term is -1. Hence
  2^b/|x| >= 2^b D_s/A' > D_s/[2(1+2^-b)] > D_s/3 >= (2b+2)/3.
Let H_S(k) be the finite maximum of the absolute ratios within minimal zero sums of at most k signed rational S-units, as guaranteed by ESS. If this distinguished block has length k, then
  2b+2 < 3 H_{2,3,5}(k).
In particular t is bounded by the size of this ONE block. The number of terms elsewhere and all five-charges are unrestricted. If M_base bounded, compressed expansion has bounded total terms and this also proves the earlier base packet result directly without either Capelli or the charge lemma.

## B. Bounded t: the full exponent target block

Once t belongs to a fixed finite set, the corresponding F=2^(2^t)+1 belongs to a finite set of fixed integers. Factor F out of 2^a+1; its ordinary roots occur with multiplicity one, hence the quotient's ordinary roots own complete disjoint trees. Expand the quotient 5^c times their root product and multiply every term by F. These are integral units in the fixed finite alphabet S'={2,5} union all prime factors of the finitely many F's. All forest terms are divisible by any odd prime divisor r of F, whereas neither 1 nor 2^a is divisible by r. In the exact zero sum, the minimal block containing -1 must contain -2^a. Thus if its length k' is bounded, ESS bounds the ratio 2^a, hence a. In the uncompressed expansion this is also the block containing the leading term by the dominant-subsum lemma in PROOF.md; no such assertion about the individually compressed leading term is required.

For a odd F=3, for a=2 mod4 F=5, so S' can be chosen {2,3,5} in both branches.

Consequence: any a-divergent sequence with bounded t forces the target-containing block of this factored expansion to grow without bound in EVERY minimal partition. On sequences t->infinity the -2^(2^t) block in the modified base expansion grows without bound, even if only that block was hypothesized bounded. Equivalently, uniform bounds on these two distinguished block lengths (first for t>=2, second after t is bounded) suffice for a bounded, without bounding the rest of either forest. The required uniform block-length bounds remain unproved. For fixed finite S with arbitrary other odd hubs the first proof also works for sufficiently large t (F coprime to S by root orders); if 3 is already a hub its factor is in the smooth multiplier, and if not it is an ordinary child which can be removed. The fixed-S hypothesis in ESS is essential.

## Actual regression

Local standard-Python protected_block_check.py actually ran:
{"abundance_profiles":965,"mod3_protection":19,"nondivisible_term":13875,"profiles":978,"terms":88786}
PASS: protected-block term bounds, arithmetic only.
SHA256 script 1edb83b2139bc4194b494f42ece18bed49ad4f6aece0aed00609e48b1e4c625a; log c552c034f11195b8c66ab9fce9471e2d745bcb893505724c2f986b48e9bb2ba8. Synthetic forest labels need not be prime or actual UPNs. Tests concern exact expansion, term magnitudes and modular protection; no finite verification of the ESS theorem, no Lean/kernel/axiom check or submission. ESS: https://annals.math.princeton.edu/2002/155-3/p04 . Prior source-local-sunit-fermat-20261214 and even-parity-local-dyadic-20261214 credited. H2 remains open.