# Independent review: arbitrary disjoint-block cancellation bounds

2026-12-06 JST. Starting main supplied by the parent: `0278529680b8d3d7e14a8ff8c53a6eaccf0894f3`. This is a scratch review, not a repository edit or publication. The original H2 and Erdős #1052 remain open.

## 1. Decision and exact scope

The proposed extension is mathematically valid for **nonempty pairwise disjoint ancestor-admissible additions at one fixed base cut**. Blocks may have arbitrary finite depth, branching, and multiple initial roots. The all-pair collision inequality, vanishing mean exponent, arbitrary-positive-threshold exponential density, and both refinements stated below hold.

The extension is not a result about arbitrary successive blocks along a single dependency chain. It also does not show that a large source exponent forces a wide base frontier or a large-cancellation subfamily.

The required conditions are explicit:

- S is one complete ordinary prime forest from the exact restricted equation E.
- A_0 is an ancestor ideal of S.
- B_1,...,B_r are nonempty subsets of S minus A_0, pairwise disjoint.
- Each A_0 union B_i is an ancestor ideal.
- r>=1. All labels are distinct ordinary primes outside {2,5}.

For every J contained in [r], the union A_J=A_0 union union_(i in J) B_i is then an ancestor ideal. Empty blocks must be excluded: they would produce denominator 1, repeated cuts, and zero collision differences.

## 2. Reduced denominators and the available root budget

Let Q=beta^n+1, gamma=7-beta, and let t=gamma^k-beta^d be the established positive source residual, with

\[
1\le t<\beta^d\le\beta^n<Q.
\]

Write R_base for the product of the roots remaining at A_0. The source identity and root replacement give

\[
R_{\rm base}\le R_0\le Q.
\]

Let C_i be the set of base-frontier roots contained in B_i, and let N_i be the new boundary roots exposed inside those components when B_i is removed. Telescoping the rows of B_i gives

\[
F(B_i)=\prod_{p\in B_i}\frac{p+1}{p}
=\frac{\beta^{H(B_i)}\gamma^{W(B_i)}\prod_{q\in N_i}q}
{\prod_{p\in C_i}p}
=\frac{s_i}{t_i}.
\tag{1}
\]

This displayed fraction is reduced. The denominator labels are ordinary primes, so they do not divide the smooth factor; the exposed boundary labels are different vertices and hence different primes. Consequently

\[
t_i=\prod_{p\in C_i}p>1.
\tag{2}
\]

Every nonempty B_i contains at least one base-frontier root. Indeed the path from any vertex of B_i back to its current root must also lie in B_i. The C_i are pairwise disjoint. Thus the t_i are pairwise coprime and

\[
\boxed{T:=\prod_{i=1}^r t_i\mid R_{\rm base},\qquad T\le Q.}
\tag{3}
\]

In particular r is at most the number of roots of the base frontier. Allowing deeper blocks alone cannot turn a width-one frontier into arbitrarily many such independent blocks.

## 3. Arbitrary two-cut collision, including incomparable choices

For J contained in [r], put F_J=product_(i in J)F(B_i), and let g_J=g_(A_J). These remain positive divisors of t. The general root-replacement identity is

\[
M_J\Delta_{A_J}=V_0-R_{\rm base}F_J,
\qquad M_J=\beta^{H(\bigcup_{i\in J}B_i)}
\gamma^{W(\bigcup_{i\in J}B_i)}.
\]

If F_J/F_K=a/b is reduced, a common divisor of g_J,g_K divides

\[
bM_J\Delta_{A_J}-aM_K\Delta_{A_K}=(b-a)V_0.
\]

It is coprime to V_0 because it divides t and gcd(t,10)=1. Hence

\[
\boxed{\gcd(g_J,g_K)\mid D(J,K):=|a-b|.}
\tag{4}
\]

No ordinary root is inverted in this proof.

Take J!=K and put U=J minus K, Z=K minus J. Since all blocks are disjoint, their vertex unions in U and Z are disjoint. The largest differing prime proves F_U!=F_Z: it divides a denominator side but no product of smaller-prime numerators on the opposite side. Its own numerator p+1 is also coprime to p. Thus D(J,K)>0.

Put T_L=product_(i in L)t_i. Before reducing F_U/F_Z, its numerator and denominator are

\[
X=\prod_{i\in U}s_i\prod_{i\in Z}t_i,
\qquad
Y=\prod_{i\in U}t_i\prod_{i\in Z}s_i.
\]

Their difference is

\[
|X-Y|=T_{U\cup Z}|F_U-F_Z|.
\]

Each of F_U,F_Z is the abundance product of a subset of S, so it belongs to [1,F(S)] with F(S)<2. Reduction decreases the positive difference, giving

\[
\boxed{1\le D(J,K)\le|X-Y|<T_{J\mathbin\triangle K}.}
\tag{5}
\]

This proof does not require J and K to be comparable. It is the key difference from a chain-only use of the collision bound.

For the exact source excess

\[
\alpha=F(S)-1
=\frac{\beta^{H(S)}t-1}{Q},
\qquad0<\alpha<\frac t{\beta^d}<1,
\]

the identity |x-y|<=xy-1 for x,y>=1 also gives

\[
\boxed{D(J,K)\le\alpha T_{J\mathbin\triangle K}.}
\tag{6}
\]

The sign in (6) is non-strict; the sign in (5) is strict.

## 4. The whole-cube mean and its two refinements

Order blocks so that t_1<=...<=t_r. For 1<=j<=r, put T_j=t_1...t_j and L=2^j. Let D_J be the product of D(U,Z) over all unordered distinct pairs U,Z in the j-coordinate cube.

For arbitrary positive divisors h_1,...,h_L of t,

\[
\prod_a h_a\mid t\prod_{a<b}\gcd(h_a,h_b).
\tag{7}
\]

At each prime-power level this is z<=1+binomial(z,2), summed over levels. The lemma is already present in the preceding reports and is reused here.

Fix the coordinates outside the first j blocks. Outside factors cancel, so the same D_J works on every fiber. By (4) and (7), each fiber product divides tD_J, and therefore

\[
\prod_{K\subseteq[r]}g_K\mid(tD_J)^{2^r/L}.
\tag{8}
\]

Every one of the j coordinates differs on L^2/4 unordered pairs. Applying (5) to every pair yields

\[
D_J<T_j^{L^2/4}.
\]

Since L>=2, there is at least one pair, and strictness is justified. Consequently

\[
\boxed{\operatorname{GM}(g_K)
<t^{1/L}T_j^{L/4}.}
\tag{9}
\]

It is harmless to state (9) with <= in the public theorem.

There are L(L-1)/2 unordered pairs. Using (6) instead gives the first proposed refinement:

\[
\boxed{\operatorname{GM}(g_K)
\le t^{1/L}\alpha^{(L-1)/2}T_j^{L/4}.}
\tag{10}
\]

For the second refinement, define E_i=s_i-t_i>0. Adjacent block choices in coordinate i have reduced ratio s_i/t_i or its reciprocal, so their reduced difference is exactly E_i. There are L/2 such edges in coordinate i. Every coordinate appears in L(L-2)/4 of the remaining, nonadjacent differences. Thus

\[
D_J\le
\left(\prod_{i=1}^jE_i\right)^{L/2}
T_j^{L(L-2)/4},
\]

and hence

\[
\boxed{\operatorname{GM}(g_K)
\le t^{1/L}
\left(\prod_{i=1}^jE_i\right)^{1/2}
T_j^{(L-2)/4}.}
\tag{11}
\]

For j=1, D_J=E_1 exactly and (11) is GM<=sqrt(tE_1), not necessarily sqrt(t). For j>=2 the bound on D_J using the nonadjacent pairs is strict. This refinement specializes to the earlier immediate-root theorem because a one-vertex block has E_i=1.

## 5. A uniform vanishing exponent

The j smallest denominator weights satisfy T_j^r<=T^j<=Q^j. Therefore for each j,

\[
\operatorname{GM}(g_K)
\le Q^{2^{-j}+j2^j/(4r)}.
\]

Taking the minimum gives

\[
\boxed{\operatorname{GM}(g_K)\le Q^{\varepsilon'_r},
\qquad\varepsilon'_r=
\min_{1\le j\le r}\left(2^{-j}+\frac{j2^j}{4r}\right)
\longrightarrow0.}
\tag{12}
\]

For r>=16 choose b=log_2(r)>=4 and j=floor((1/2)log_2(r/b))+1. Then j<=b/2, 2^j<=2 sqrt(r/b), and 2^(-j)<sqrt(b/r). These are the same estimates used before; dropping the older minus-two term does not affect their validity. Thus

\[
\boxed{\varepsilon'_r<\frac54
\sqrt{\frac{\log_2r}{r}}\quad(r\ge16).}
\tag{13}
\]

There is no adjacency half-bound in general. For small r, the choice j=1 only gives epsilon'_r<=1/2+1/(2r), which is <=1 and equals 1 at r=1. An unconditional epsilon'_r<=1/2 must not be imported from the one-vertex-block theorem.

## 6. Exponential density for every positive threshold

Take any s>=2 cuts from one j-coordinate fiber. Combining (4), (5), and (7), with a_i counting how many selected cuts contain coordinate i, gives

\[
\prod_{a=1}^s g_{K_a}
\le t\prod_{a<b}D(K_a,K_b)
<t\prod_{i=1}^j t_i^{a_i(s-a_i)}
\le tT_j^{\lfloor s^2/4\rfloor}.
\tag{14}
\]

If all factors are at least Q^theta, then

\[
Q^{s\theta}<Q^{1+(j/r)\lfloor s^2/4\rfloor}.
\]

Consequently at most s-1 such cuts lie in a fiber whenever

\[
s\theta\ge1+\frac jr\left\lfloor\frac{s^2}{4}\right\rfloor.
\]

For 0<theta<1 choose

\[
s=\lceil2/\theta\rceil,\quad f=\lfloor s^2/4\rfloor,
\quad j=\left\lfloor\frac{r(s\theta-1)}f\right\rfloor.
\]

Here s>=3 and 0<(s theta-1)/f<1, so 0<=j<=r-1. At j=0 set T_0=1 and simply use the cardinality-one fibers; more generally fibers of size below s already have the required capacity. Partitioning the full cube gives

\[
\boxed{\frac{\#\{K:g_K\ge Q^\theta\}}{2^r}
\le\min\{1,(s-1)2^{-j}\}.}
\tag{15}
\]

For each fixed 0<theta<1 this is exponential decay in r. For theta>=1 the family is empty since g_K<=t<Q. No premise t>=Q^delta is needed. All prime-factor compositions of g_K are included.

## 7. Genuine exact-E control: adjacency coprimality fails

Use the known exact-E control (a,e)=(18,4). The binary source has d=6, k=3, t=5^3-2^6=61. A valid cut leaves precisely the complete forest I={7,37,19}, with rows 7+1=8, 37+1=2*19, and 19+1=4*5. Hence

\[
V=2^6\cdot5=320,\quad R=7\cdot37=259,
\quad\Delta=61,
\]
\[
u=5^2\cdot259-2^{12}=2379=61\cdot39,
\qquad g=61.
\]

Take B=I as a single deep block. Removing it produces the empty complement, with Delta=0, u=t=61, and g=61. Its reduced block ratio is

\[
F(B)=320/259,\qquad E=320-259=61.
\]

The adjacent block choices therefore have gcd(61,61)=61. The one-block cube has cancellation mean 61=sqrt(tE), so (11) is sharp in this example. Its fixed-modulus support at m=61 has density 1. This is a genuine exact-E example outside H2, not merely a relaxed forest.

## 8. Comparison against the concurrent weighted-chain proof

The concurrent proof was retrieved in full through the GitHub blob API from `miracleyacchi-lab/open-math-research`, blob `b6faa04eae8e79944efd56bed915cfee4950f539`, associated with the parent's reported commit prefix `09dbb1c`. Its title is *Weighted-chain cancellation on arbitrary disjoint forest blocks (2026-12-06 JST)*.

It already establishes the correct arbitrary disjoint-block setting, identifies the consumed-root denominators, and uses the integer divisor-product lemma (7). Those items are prior inputs and must not be presented as newly discovered here.

Its separation statement is explicitly restricted to comparable S proper subset S'. With T<=t^L, it obtains a chain capacity, then a Lubell bound and a mean estimate. Its additional cheap-subcube corollary still requires a suitable relation T_J<=t^(L_J) and L_J=o(sqrt(|J|)) for the normalized mean conclusion.

The present extension uses the signed numerator difference for **arbitrary** distinct choices, including incomparable choices, to obtain (5). This supports all-pair fiber products and the unconditional Q-scale bounds (12) and (15). Those conclusions do not appear in the retrieved concurrent proof. The older chain statement retains its own chain-specific conclusion and its normalization by t; no blanket claim that every older conclusion is subsumed is needed.

The one-vertex weighted-cancellation report already supplies the all-pair mean/tail strategy. The accurate new description is its extension to arbitrary nonempty disjoint ancestor-admissible blocks through their exact consumed-root denominators, with changed adjacency terms. It is not a new general coding principle or a claim of worldwide priority.

## 9. What remains unproved

All these results are necessary conditions within one fixed-base Boolean block family. They do not show that n large forces r large, or that a large solution requires enough large g_K to contradict the bounds. They do not construct low-height protected blocks. Blocks in different successive stages can reuse descendant root mass, so the single budget T<=Q cannot be summed repeatedly along an arbitrary deep chain without a separate argument.

The original request to obtain a source-forcing bridge from Q=beta^n+1 and u_empty=1 remains unresolved by this extension. It should be recorded as such. The exact source identities are used for the genuine denominator budget and t<Q, but the derived upper bounds alone do not close either divergent H2 regime.

## Final review outcome

All proposed formulas in the parent's final candidate are valid with the stated nonempty/addition hypotheses and boundary distinctions. Both alpha and E_i refinements are valid. The r>=16 constant 5/4 is valid. The genuine exact-E example correctly disproves importing adjacent coprimality or half-density. The historical comparison is based on the actual retrieved concurrent proof, not only its ledger summary.

## 10. Final public-candidate and README audit

The complete candidate `research/Erdos1052/Reports/arbitrary-block-cancellation-20261206/PROOF.md` was read after drafting. No mathematical error was found in the main theorems, source-excess refinement, adjacent-gap refinement, or exact-E control. The proof correctly limits itself to independent blocks at one base, rather than arbitrary dependent cut chains.

The general-threshold condition in public equation (17),

\[
U^s\ge tP_j^{\lfloor s^2/4\rfloor},\qquad U>0,
\]

correctly implies at most s-1 values g>=U in each j-fiber. It does not require U to be integral or to satisfy U^2>t. The strict subset product inequality excludes equality as well. Fibers of size smaller than s, including the j=0 case, are handled by cardinality. The all-positive-theta corollary follows with the specified floor and ceiling choices.

The source limitation in public Section 7 is mathematically correct. At fixed transfer X, the binary t_2 is fixed; along a bounded-X family it is uniformly bounded and can be made fixed on a subsequence. Hence if binary Q tends to infinity, every fixed Q^theta threshold eventually exceeds t_2, making that tail empty for the elementary reason g<=t_2. This does not exclude an unbounded binary exponent. The wording `At bounded X, t_2 is fixed` was flagged and the parent agreed to replace `fixed` by `bounded`. A definition of X and Y through the two source parameters was also requested:

\[
X=k_{*,2}=d_5,\qquad Y=d_2=k_{*,5}-1.
\]

The boundary control was independently recomputed with exact integers: the displayed ten-prime P and (a,e)=(18,4) satisfy E, and the cut data are Q=262145, R=259, V=320, t=61, u=2379, Delta=61, g=61, F(B)=320/259, with terminal g=61.

The README was then checked against the proof and the saved result JSONs. One substantive presentation correction was identified: for arbitrary j, one must not write

\[
\operatorname{GM}(g)\le t^{1/L}P_j^{L/4}\le Q^{\varepsilon'_r}
\]

with epsilon'_r already minimized over j. The correct order is

\[
\operatorname{GM}(g)\le t^{1/L}P_j^{L/4}
\le Q^{2^{-j}+j2^j/(4r)}\quad\text{for every }j,
\]

followed by a separate conclusion GM(g)<=Q^(epsilon'_r). Equivalently, the intermediate expression could be restricted to a minimizing j, but splitting the statements is clearer. The main PROOF already had the correct order. This README correction was sent to the parent for application.

The README's historical table is consistent with SOURCE_HISTORY, with one clarification recommended: bounded binary periodic/nested description cost bounds a,X,e, while bounded five-side description cost alone bounds e,X and does not bound a. The distinctions concerning root width, nonempty admissible blocks, both parities of e, low heights, and unresolved source forcing are otherwise accurate. For self-contained definitions, the README should state a,e>=1, P finite, and r>=1 explicitly.

Saved-result consistency was checked without claiming a rerun of all programs. The README's main counts match `audit-result.json`: 23,577 families; 331,824 pairs, including 116,241 incomparable pairs; 46,349 mean bounds; 86,247 fiber divisibilities. The independent result has 8 source profiles, 926 families, 4,567 pair checks, and 1,440 mean-product checks. The source probe reports 112 attempted inputs and 104 explicit rejections, leaving 8 admitted closures, with 75 cuts, 126 one-step recurrences, and 2 comparable common-support pairs. The known-E audit totals 3 controls, 48 cuts, 641 pairs, 300 transfer identities, and 29,700 truncated identities. All four saved results report PASS. The main local-source family count 926 agrees with the independent implementation.

Both main and independent saved results explicitly report zero nonempty, nontrivial-capacity actual-source fibers for the tested exponential-tail thresholds. The README discloses this rather than presenting empty or cardinality-trivial tests as positive coverage. The displayed M/C/OPEN status and the absence of new Lean kernel acceptance are appropriate. Historical sources are reused with their actual access scope; no complete rereading of every external reference is claimed.

### Final readback after corrections

The corrected files were read back. The README now states each j-dependent estimate first and takes the minimum in a separate formula, fixing the identified inequality-chain issue. It explicitly states a,e>=1, P finite, and r>=1. Its periodic/nested-description table distinguishes the binary-side bound on a,X,e from the five-side bound on e,X. The PROOF now defines X,Y in Section 7 and uses `t_2 is bounded` in the bounded-X regime. These changes resolve all points raised in this review.

Reviewed final text fingerprints:

- PROOF.md: 16,994 bytes; SHA256 `c100f5900fff31c53268562817eb48650976e65a1fd46555473a691e7d43dead`.
- README.md: 9,264 bytes; SHA256 `1ce1c64f3a4f0dde4b6f105d4cc802f04d492c9a60d24e2cae076b452fa3c629`.

The saved `script_sha256` values in the primary, independent-block, and source-probe result JSONs also match their current script files. No complete test rerun is claimed by this readback review.

**Final decision: PASS for the mathematical proof, the README's formulas and scope, the historical comparison as stated, and consistency with the saved finite-check results. No remaining mathematical or scope correction is requested. Original H2 and Erdős #1052 remain open; no new Lean kernel acceptance is implied.**
