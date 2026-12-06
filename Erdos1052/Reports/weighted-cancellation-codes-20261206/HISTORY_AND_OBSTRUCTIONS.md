# Weighted cancellation codes: historical scope and remaining obstructions

2026-12-06 JST. Reference snapshot: main `7440a70` as supplied for this continuation; the retrieved ledger blob is `e08adf0fce37c935ca0d21f16102ec6ec13964a0`. This is an independent audit and obstruction note. No new repository write or official submission was performed by this audit.

## 1. Historical comparison and the actual new content

The previous historical audit fully read ledger lines 1–1700 and selected original files. This continuation searched all 3397 lines of that local ledger and read the new tail at `7440a70`, including the Boolean-cancellation, private-coordinate, and linear-cancellation-mass entries. Searches included weighted code/distance/threshold, Hamming, Plotkin, large cancellation, and symmetric-difference distance. Relevant source records were read rather than treating keyword absence as an archive-wide proof of novelty.

The nearest predecessors are:

| Prior result | What it controls | Difference from the current weighted threshold argument |
|---|---|---|
| [Boolean cut cancellation](https://github.com/miracleyacchi-lab/open-math-research/blob/253bb4789f00e360cc5d20b0f07f6799447107cb/Erdos1052/Reports/boolean-cut-cancellation-20261206/PROOF.md) | Cuts sharing the same prime-power level; above an explicit collision modulus they have a minimum unweighted Hamming distance. | The new threshold argument counts large **entire gcd values** even when their prime factorizations differ. |
| [Linear cancellation mass](https://github.com/miracleyacchi-lab/open-math-research/blob/5734c5746396714d752cb7786a12d40f09e25085/Erdos1052/Reports/linear-cancellation-mass-20261206/PROOF.md) | Actual vertices satisfying `m|2p+1`, and full-frontier base cuts with unusually dense support at a large prime-power level. | Large `g_A` can accumulate many smaller prime powers; the new argument does not need one dominant common prime power. |
| [Private-coordinate packing](https://github.com/miracleyacchi-lab/open-math-research/blob/7a3305b158384241478d3e47ed430ca7839164a0/Erdos1052/Reports/frontier-private-coordinates-20261206/PROOF.md) | Fixed-degree products for arbitrary disjoint ancestor-admissible blocks, conditional on a sufficiently large protected modulus and inexpensive residual products. | It does not give the existence of favourable blocks. The new tail estimate does not supply that missing existence statement either. |
| residual-product-packing / internal-cofactor-intervals | Weighted budgets for small absolute forward residuals at protected moduli. | These are bounds on how many cheap residuals can occur, rather than a guarantee that cheap residuals occur. |

No identical large-g weighted code or weighted Plotkin theorem was found in the searched records. This is a statement about the reviewed ledger and selected original papers, not worldwide priority or a complete reproof of every linked file.

## 2. Independent check of the weighted-threshold mechanism

Use the exact source definitions of the main report. At a fixed cut, select r available ordinary roots `p₁,…,p_r`. For its Boolean extensions B, let `g_B|t` be the dual cancellation factor. For distinct B,C, the prior arbitrary-pair lemma gives

\[
\gcd(g_B,g_C)\mid |\operatorname{num}(F_B/F_C)-\operatorname{den}(F_B/F_C)|.
\]

Put `U=B\C`, `W=C\B`. Since both are subsets of a genuine source forest,

\[
1\le F(U),F(W)<2.
\]

The unreduced numerator difference is

\[
\left(\prod_{i\in U\cup W}p_i\right)|F(U)-F(W)|
<\prod_{i\in B\triangle C}p_i.
\]

Distinctness of the rational products follows from the largest differing prime. Reduction can only decrease the positive numerator difference. Therefore

\[
\boxed{\quad g_Bg_C<t\prod_{i\in B\triangle C}p_i.\quad}
\tag{1}
\]

The step uses `lcm(g_B,g_C)|t`; it does not require the two gcd values to share one specified prime power.

If `g_B,g_C≥T` and `T²>t`, their weighted distance satisfies

\[
\prod_{i\in B\triangle C}p_i>T^2/t.
\]

Projection away from any coordinates whose prime product is at most `T²/t` is injective on the large-g family. Multiplication over all pairs gives the weighted Plotkin inequality

\[
(T^2/t)^{\binom s2}<R^{\lfloor s^2/4\rfloor},
\qquad R=\prod_{i=1}^r p_i,
\tag{2}
\]

**for s≥2**. The cases s=0,1 must be separated: the displayed strict inequality would otherwise read `1<1`. Because `T²>t`, the large-g family is also adjacency-free and always has size at most `2^(r−1)` when `r≥1`.

The argument applies to an arbitrary selected Boolean subcube, not only the full frontier: its selected root product is at most the remaining frontier product, which is at most the original source root product. Thus `R≤Q=βⁿ+1` is available. The current threshold/Plotkin result is a genuine upper bound on all large cancellation factors, regardless of how their prime powers are distributed.

### 2.1 The subsequent arbitrary-fibre aggregation

During the continuation the main proof was further strengthened by an arbitrary k-coordinate fibre argument. This step was independently checked algebraically here; the finite checker below is not claimed to be an end-to-end implementation of it.

Choose k of the r coordinates, put `L=2^k`, and let D_J be the product of all positive reduced numerator differences within that fibre. A valuation/lcm bound gives

\[
\prod_{B\text{ in fibre}}g_B
\mid t\prod_{\{B,C\}}\gcd(g_B,g_C)
\mid tD_J.
\]

The first divisibility is general integer bookkeeping already related to the earlier frontier lcm bounds. Its systematic use over all `2^k` choices is the new application. Adjacent differences equal one. For each selected coordinate, `L²/4` unordered pairs differ on it, of which `L/2` are adjacent. Thus

\[
D_J\le P_J^{L(L-2)/4},\qquad P_J=\prod_{i\in J}p_i.
\]

Outside coordinates cancel in each ratio, so the same D_J works in every fibre. Averaging the fibre bounds and choosing the k smallest roots gives

\[
\operatorname{GM}(g_B)
\le t^{2^{-k}}P_J^{(2^k-2)/4}
\le t^{2^{-k}}R^{k(2^k-2)/(4r)}.
\]

Therefore, with `R<=Q` and `t<Q`,

\[
\frac{\operatorname{mean}(\log g_B)}{\log Q}
\le\varepsilon_r
:=\min_{1\le k\le r}
\left(2^{-k}+\frac{k(2^k-2)}{4r}\right),
\qquad\varepsilon_r\longrightarrow0.
\]

For example, `k=floor((log₂r)/2)` for sufficiently large r already proves convergence to zero. Consequently the fraction with `g_B≥Q^θ` is at most `ε_r/θ` for every θ>0. This aggregation includes arbitrary accumulation of small prime powers and does not rely on their individual cut densities. No previous arbitrary-fibre/lowest-root-product estimate yielding this `ε_r→0` was found in the reviewed records. The older two-face bound has fixed dimension two; the older Hamming-ball argument controls a shared prime-power level through a collision modulus.

This is a stronger mean upper bound for cancellation, not an upper bound for the reduced height. The direction issue in the next section remains unchanged.

## 3. Cancellation upper bounds do not give small reduced heights

The exact identity and the prior lower bound are

\[
u_A+\gamma^{j_A}\Delta_A=\beta^{h_A}t,
\qquad
L_A=\max(\Delta_A/g_A,u_A/g_A)
\ge\frac{tV_A}{2\gamma^k g_A}.
\tag{3}
\]

For a fixed unreduced pair, reducing g makes the height larger. Consequently an upper bound on a product of cancellation factors leads to a **lower** bound on products of reduced heights. It cannot be turned into an upper bound or the existence of a favourable low-height block by a pigeonhole reversal.

A direct consequence of the same identity makes the issue particularly explicit for disjoint blocks. Suppose `A_i=A₀∪B_i`, `r≥2`, the nonempty blocks B_i are pairwise disjoint, and the remaining own charge at A₀ is H. Write `b_i=H(B_i)` and `h_i=H−b_i`. Then

\[
\sum_i h_i\ge(r-1)H.
\]

Since `q_i=t/g_i≥1` and `q_i β^{h_i}=y_i+γ^{j_i}x_i`, all `L_i=max(x_i,y_i)≤K` would imply

\[
\boxed{\quad(r-1)H\le r\log_\beta((1+\gamma^k)K).\quad}
\tag{4}
\]

At fixed transfer X, the factor γ^k is fixed in each source. Low maximum-height blocks must therefore lie where little own charge remains. This is a direct consequence of existing identities, not a new finiteness theorem. It does **not** apply if only forward y is assumed small while reverse x is large, or conversely.

## 4. What fixed X already gives

Fixed X is not an unresolved problem on the five-source side. The charged-prefix result, recorded at ledger lines 1092–1098, proves for actual H2 and both parities that

\[
e\le 2^{m_5}X+(2^{m_5}-1)\lfloor\log_5Y\rfloor
\le5^X\bigl(X+\lfloor\log_5(3X)\rfloor\bigr),
\]

where `Y=floor(log₂(5^X))` and m₅ is the number of positive five-charge vertices. The ledger identifies original report commit `c21651ee0bb3f241a7e05a47545903d447180111`, readback blob `57e07c409a99df279b1c9e5304b32bc5b74e196d`. This audit reread the ledger statement; it did not rerun that historical verifier or newly reprove the cap.

Hence bounded X gives finitely many e. The true five-source forest is uniquely determined by its actual source `5^e+1` and complete ordinary closure, so there are finitely many five-source forests. Along a hypothetical bounded-X divergent sequence, one can pass to a subsequence with X,Y,e,D₅ fixed. What remains open is binary a divergence with genuinely prime source forests, including incomparable supports and the previously unrestricted large-growth regimes. A fixed-X cap on e must not be presented as a cap on a.

## 5. Why consuming the whole frontier loses the protected ordinary modulus

The private-coordinate theorem begins with

\[
M(A_0)=\gamma^{c+W(A_0)}R_0,
\]

and disjoint blocks with reduced denominators t_i. These t_i are the products of the original remaining roots consumed by the blocks. Its forward protected modulus and reverse protected modulus satisfy

\[
G\mid M(A_0)/\prod_i t_i,
\qquad G_R\mid R_0/\prod_i t_i.
\]

If the blocks consume **all** original frontier roots, as do the singletons of the full frontier, then

\[
\boxed{G\mid\gamma^{c+W(A_0)},\qquad G_R=1.}
\tag{5}
\]

The displayed forward factor is at most `5^X` in the binary source and at most `2^(Y+1)` in the five source. It is uniformly bounded at fixed X. Thus a full-frontier cancellation estimate does not automatically provide the exponentially large protected ordinary modulus needed by a favourable private-coordinate packing application. A large unconsumed ordinary component must be retained, and its compatibility with inexpensive residual products is a separate obligation.

The empty-complement endpoint `L=1,g=t` does not solve this problem. With `r≥2` disjoint nonempty blocks, the complement of `A₀∪B_i` contains every other block B_j, so it is nonempty. The terminal cut cannot be selected as one member of such a family.

## 6. Explicit two-source local countermodel to the reversed implication

This model retains distinct genuine prime labels, complete local rows, two disjoint forests, the exact terminal relation and all local dual-cut algebra. It deliberately **does not** retain the genuine source-root equalities. It is not an exact E or H2 witness.

Take the fixed prime-leaf forests

\[
S_2=\{3,7,31\},\qquad S_5=\{19,79,199\}.
\]

Their rows are all smooth:

\[
4=2^2,\ 8=2^3,\ 32=2^5;\qquad
20=2^2\cdot5,\ 80=2^4\cdot5,\ 200=2^3\cdot5^2.
\]

Therefore

\[
F(S_2)=1024/651,\qquad F(S_5)=320000/298699,\qquad F(S_2)F(S_5)<2.
\]

Choose arbitrarily large X with

\[
\frac53\le T=\frac{5^X}{2^Y}\le\frac74,\qquad
Y=\lfloor X\log_2 5\rfloor,\quad Y\ge9.
\tag{6}
\]

There are infinitely many such X. Indeed `log₂5` is irrational, since equality to a rational would give equal positive powers of 2 and 5. Irrational rotations are dense: a pigeonhole approximation gives an arbitrarily small nonzero step modulo one, whose multiples enter every interval; the same argument applies to every tail. Apply this to the interval between `log₂(5/3)` and `log₂(7/4)`.

The bounds in (6) lie strictly between `F(S₂)` and `2/F(S₅)`. Use local relaxed targets

\[
(\beta,\gamma,d,k)=(2,5,Y,X),\qquad(5,2,X,Y+1).
\]

They define the genuine numerical terminal expressions

\[
t_2=5^X-2^Y,\qquad t_5=2^{Y+1}-5^X,\qquad
t_2+t_5=2^Y,\quad\gcd(t_2,t_5)=1.
\]

Both forests have width three, so each has an eight-cut full Boolean cube. For every nonempty complement I define its actual local smooth mass V, root product R, `Δ=V−R`, and `u=γ^(k−w)R−β^(d+h)`. The target inequalities imply `u>0`, and all dual identities hold.

But every Δ is fixed independently of X:

\[
1\le\Delta\le373\quad\text{in }S_2,\qquad
1\le\Delta\le21301\quad\text{in }S_5.
\]

Thus `g=gcd(u,Δ)` has a fixed upper bound on every nonempty complement. Writing `A=2^Y`, the gap in (6) gives the explicit lower estimates

\[
u\ge(61/217)A\quad(S_2),\qquad
u\ge(93495/160000)A\quad(S_5).
\]

For example, the first follows from `u=AR(T−F(I))`, `R≥3`, and `F(I)≤1024/651`. The second follows from `u=A5^h(2/F(I)−T)`, `5^h≥5`, and `F(I)≤320000/298699`.

Consequently **every nonempty-complement reduced height tends to infinity**. The unique empty complement has `g=t,L=1`. Any prime-power level above 21301 can occur only at that endpoint, so its cube density is at most `1/8`. Any whole gcd above that threshold likewise occurs only at the endpoint. The new large-g coding bounds are entirely compatible with this behaviour.

The omitted source condition is explicit. At the initial empty cut, a genuine source forest must satisfy

\[
\gamma^cR_0=\beta^n+1,\qquad u_{\varnothing}=1.
\]

In the model `n₂=Y+10`, `n₅=X+4`, but its initial residuals grow like `2^Y` and are not 1. Its direct source valuations also are not those of the corresponding actual powers. It proves only that the local identities, terminal coprimality and cancellation sparsity cannot by themselves force a useful low-height block. It does not refute a theorem using the full source-root equations.

The independent exact checker uses X=18,21,49,164. At X=18,Y=41 the minimum nonempty height is 2,647,998,774,667 in S₂ and 78,590,938,789 in S₅; their largest nonempty cancellations are only 1 and 99. These are illustrative finite controls for the symbolic construction, not evidence for an actual H2 sequence.

## 7. A different existing relaxation: exact sources but composite labels

The prior [exact integer-labelled padding report](https://github.com/miracleyacchi-lab/open-math-research/blob/7440a70/Erdos1052/Reports/exact-integer-padding-20261205/PROOF.md), proof blob `387397e27a419134fb8fd9772b06551f395bc012`, was fetched and read in this continuation. It constructs

\[
a=232\cdot3^j,\quad e=44,\quad X=29,\quad Y=67
\]

with exact two-source products, row identities and the relaxed product equation, using distinct odd integer labels. This is stronger than dropping the source equations, but the labels are composite and not pairwise coprime. Also `v₂(a)=3` violates a displayed H2 dyadic exclusion. It is not an actual unitary-divisor equation with those composite labels and is not a H2 counterexample.

Together the two relaxations identify different missing inputs: one retains genuine prime rows but drops the source-root equalities; the other retains exact source equalities but drops genuine prime-factor capacities. Neither justifies omitting both requirements from a finiteness argument.

## 8. An unconditional joint bound for small prime-power levels

For an integer B≥2 put

\[
\Lambda_B=\operatorname{lcm}(1,\ldots,B),\qquad s_B(t)=\gcd(t,\Lambda_B).
\]

Terminal coprimality gives the exact identity

\[
s_B(t_2)s_B(t_5)=\gcd(t_2t_5,\Lambda_B)\mid\Lambda_B.
\tag{7}
\]

Thus two separate crude bounds by `Λ_B` should not be multiplied into `Λ_B²`. In a nontrivial Boolean cube, each prime-power level has density at most one half by adjacent coprimality. For any two source cubes, their low-level parts `g^{low}=gcd(g,Λ_B)` therefore satisfy

\[
\boxed{\quad
\operatorname{GM}_{2}(g^{low})\,
\operatorname{GM}_{5}(g^{low})
\le\sqrt{\gcd(t_2t_5,\Lambda_B)}
\le\sqrt{\Lambda_B}.
\quad}
\tag{8}
\]

Different cube sizes are handled by raising their products to a common power-of-two normalization. Also `t₂+t₅=2^Y` and positivity imply `t₂t₅≥2^Y−1`, so the total terminal logarithmic weight above the cutoff obeys

\[
\log\frac{t_2t_5}{s_B(t_2)s_B(t_5)}
\ge\log(2^Y-1)-\log\Lambda_B.
\tag{9}
\]

These are unconditional joint constraints. They require high prime-power logarithmic mass when B is too small, but do not imply that the required mass has high cut density or produces a favourable small-height block.

## 9. Optional elementary bound on mixed collision factors

This is a separate consequence of the previously proved three-factor divisibility, not a replacement for the new all-large-g tail.

For r≥3 selected roots `p₁<p₂<p₃<⋯`, let `R=∏p_i` and let c_Q,c_L be the previous quadratic and linear collision factors. With `f(p)=p(p+1)`,

\[
c_Q\mid f(p_2)-f(p_1)<p_2p_3.
\]

All `p_i` for i≥3 exceed `sqrt(c_Q)`. Consequently

\[
R>3c_Q^{(r-1)/2},\qquad c_Q<(R/3)^{2/(r-1)}.
\tag{10}
\]

This bound is valid for mixed-prime c_Q; it does not use the two-residue-class assertion that required a prime power. Also `c_L^r<R`: for `c_L≥7` use the established linear-residue root-product bound, for `c_L=3` all marked ordinary primes are at least 7, and `c_L=1` is immediate.

The existing divisibility `∏g_B | t^(N/4)c_Q^(N/8)c_L^(N/8)` therefore yields

\[
\operatorname{GM}(g_B)
<t^{1/4}(R/3)^{1/(4(r-1))}R^{1/(8r)}.
\]

This controls mean cancellation even when c_Q consists of many small prime powers. Its consequence for L is still a lower bound; it does not close the favourable-block gap.

## 10. Verification scope

Companion files are `obstruction_check.py` and `obstruction_check.json`. The checker uses only Python standard-library exact integers and fractions and imports none of the main proof's or previous reports' audit code. It checks the fixed prime-leaf examples, all their dual-cut identities and weighted pair inequalities, joint low-level divisibilities, the known true E cancellation-61 example, and finite mixed-modulus root-product controls.

This is not an independent end-to-end verification of every theorem in the main report. The local model checks explicitly assert failure of the genuine source condition. The true E control has e=4 and lies outside H2. No actual new H2 witness, absolute a/e/X upper bound, universal low-cost block existence, or Lean kernel acceptance is claimed.
