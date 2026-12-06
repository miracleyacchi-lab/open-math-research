# Independent review: pure binary quotient forests

**Reviewer:** `/root/literature_audit`  
**Date:** 2026-12-07 JST  
**Status:** M = mathematical proof; C = executed finite exact regressions; OPEN = the original H2 and general positive-budget escape.

This note concerns local ordinary-prime forests. It makes no claim to classify all unitary perfect numbers, to bound a candidate with arbitrary positive five-charge, or to prove Erdős #1052. Only the parent agent publishes repository changes.

## 1. Definitions and provenance

An ordinary prime means a prime outside `{2,5}`. For a positive odd integer `T`, its intrinsic ordinary closure `C(T)` is obtained by starting at the ordinary prime divisors of `T` and repeatedly adjoining all ordinary prime divisors of `p+1`. It is **ordinary-admissible** if, for every ordinary prime `q` in the closure,

\[
v_q(T)+\sum_{p\in C(T)}v_q(p+1)=1.
\]

Thus roots are distinct ordinary prime factors of `T`, each nonroot has a unique parent, every ordinary exponent in a row is one, and the closure is a finite complete forest. Define

\[
H(T)=\sum_{p\in C(T)}v_2(p+1),\quad
W(T)=v_5(T)+\sum_{p\in C(T)}v_5(p+1),\quad
F(T)=\prod_{p\in C(T)}\frac{p+1}{p}.
\]

Admissibility gives the exact cancellation identity

\[
T F(T)=2^{H(T)}5^{W(T)}. \tag{1}
\]

Here **pure** means `W(T)=0`, including the source valuation. This is stronger than merely having pure rows. Empty forests are allowed in the definition, but none of the nontrivial pure quotients below is empty.

Prior sources read for this review:

1. `Research/2026-12-02/Recovered/pure_prefix_cap/README.md`, blob `aa84276ba5dacbca801cf18a24fae43f4bd25230`, M1: every complete pure ordinary forest has
   \[
   F\le\frac{1180591620717411303424}{600933325557896522919}<1.964597<2.
   \]
   The pure-forest portion uses only local prime rows and completeness. It does not need exact E.
2. `prime_escape_sources/PE14_prime_power_budget_README.md`, §2: the older 3-free pure-forest bound
   \[
   U_0=\frac{767725404160}{576249850323}<\frac43
   \]
   explicitly does not assume E. Its full proof was re-read in this turn.
3. `Reports/divisibility-transfer-20261205/PROOF.md`, blob `086c50b83580abb15868becfe28c2796e5f5ca38`, especially M1 and M2. M1 excludes equal-X odd-multiple transitions of genuine E when the lower exponent is odd and at least 3, or is `2 mod 4` and at least 6. The boundary lower exponent 2 is deliberately retained. M2 contains the high-dyadic packet and alternating-layer mechanism discussed in §8 below.
4. `Reports/uniform-binary-quotient-20261206/PROOF.md`, blob `94b7a45d227d479b43f410e76abc18cd7b397041`, §2: classification of **one pure path**, including its initial source cofactor being one. This is not already a classification of branched pure quotient forests.
5. `Lean/legacy/phase9-378456c/UnaryArithmetic.lean`, blob `cd9a2c6d7deea2813e68b4f448edbfcddf981b19`, and `MinusFork.lean`, blob `d382ab28ab449355dc3c20711229e51acf302df5`. Both files were read in full. The elementary arithmetic needed below is reproduced, so no new Lean compilation or kernel-acceptance claim is made.
6. S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly **27** (1989), 317–322, [primary PDF](https://www.fq.math.ca/Scanned/27-4/graham.pdf). The primary theorem had already been checked in the previous literature audit: the complete list is 6, 60, and 87360. This review uses the recorded theorem scope and does not claim a new re-reading of that PDF in this turn.

The newly proposed individual-row height bound is **not new**. The stronger earlier bounds are in `joint-budgets-20261204/ANCESTOR_BOUND.md` (blob `9119cc1014d2491671975b8766205a5573dc05f6`) and `ARBITRARY_DEPTH_GAP.md` (blob `d9c898f5981608b6331a84e421e1ad720971d6f1`). They must not be presented as fresh progress.

## 2. Exact height normalization for every pure quotient

Let `m>=1` and odd `t>=3`, and set

\[
Q_{m,t}=\frac{2^{mt}+1}{2^m+1},\qquad d=m(t-1).
\]

Assume `Q_{m,t}` is ordinary-admissible and pure. The inherited uniform pure-forest bound gives `1<F(Q)<2`. Directly,

\[
2^{d-1}<Q_{m,t}<2^d.
\]

Consequently (1) forces the integer `H(Q)=d`: `H<=d-1` would give `F<1`, whereas `H>=d+1` would give `F>2`. Therefore

\[
\boxed{H(Q_{m,t})=m(t-1),\qquad
F(Q_{m,t})=\frac{1+2^{-m}}{1+2^{-mt}}.} \tag{2}
\]

This deduction requires neither denominator-source compatibility nor an E balance. It does not assume `F<2` as an independent hypothesis; that is an inherited theorem for complete pure forests.

Every pure leaf is a Mersenne prime `2^h-1`. By (2),

\[
\frac1{1-2^{-h}}\le F(Q)<1+2^{-m}
\]

implies `h>m`.

## 3. Local classification at m=2

**Theorem.** For odd `t>=3`, the quotient

\[
Q=\frac{2^{2t}+1}{5}
\]

is ordinary-admissible and pure if and only if `t=3`. The surviving complete forest is `13 -> 7`, with `H=4`, `W=0`, and `F=16/13`.

### 3.1 Signed factors and exact total height

For odd `t`, put `k=(t-1)/2` and

\[
A_-=2^t+1-2^{k+1},\qquad A_+=2^t+1+2^{k+1}.
\]

Then

\[
A_-A_+=2^{2t}+1,\qquad \gcd(A_-,A_+)=1.
\]

Indeed their difference is a power of two and both are odd. Exactly one is divisible by 5, since their product is divisible by 5. Purity forces `v_5(Q)=0`, hence the divisible factor has 5-adic valuation exactly one. Dividing that factor by 5 and retaining the other gives two coprime odd factors of `Q`. Their ordinary root forests are disjoint and pure, and their heights sum to `2t-2` by (2).

The case `t=5` is already impossible: by LTE, `v_5(2^{2t}+1)=1+v_5(t)`, so `v_5(Q)=v_5(t)=1`. The case `t=3` is the stated surviving forest. It remains to exclude all odd `t>=7`.

For `t>=7`,

\[
2^{t-1}<A_-<2^t<A_+,\qquad A_-/5>2^{t-3}. \tag{3}
\]

For the last inequality, `2^{k+1}/2^t=2^{-k}<=1/8`, so `A_->(7/8)2^t>(5/8)2^t`.

Suppose the factor not divisible by 5 is `A_+`. Its nonempty pure forest has height at least `t+1`, because its source exceeds `2^t`. The other source `A_-/5>2^{t-3}` has height at least `t-2`. Their sum is at least `2t-1`, contradicting the exact sum `2t-2`. Thus the uncharged factor is necessarily `A_-`.

### 3.2 The uncharged minus forest has exactly one leaf

For the pure closure of `A_-`, (3) and `1<F<2` give exactly

\[
H_-=t,\qquad F_- = \frac{2^t}{A_-}
=\frac1{1-2^{-k}+2^{-t}}. \tag{4}
\]

If a leaf exponent satisfied `h<=k`, its own factor would be at least `1/(1-2^{-k})`, strictly greater than (4). Therefore every leaf has `h>=k+1`. Two leaves would already contribute at least `2(k+1)=t+1` to `H_-=t`. There is exactly one leaf.

A finite complete forest with exactly one leaf has exactly one root and no branching. Since `5∤A_-`, that root is `A_-` itself and is prime. Its entire closure is a pure unary prime path. This is the required bridge from arbitrary branching to a unary arithmetic obstruction.

### 3.3 Self-contained unary arithmetic obstruction

Since `5∤A_-`, reduction modulo 5 shows

\[
k\equiv0\text{ or }3\pmod4. \tag{5}
\]

For a pure unary path rooted at `A_-`, each step takes the odd part of `p+1`. The first child is

\[
q_0=2^{2k}-2^k+1,
\]

and subsequently the forced labels are

\[
q_j=2^{k-j}(2^k-1)+1\quad(0\le j<k), \tag{6}
\]

because `A_-+1=2q_0` and `q_j+1=2q_{j+1}` for `j+1<k`. Every expression in (6) is odd and greater than one. The last is the leaf `q_{k-1}=2^{k+1}-1`.

If `k` is odd, then `k>=3` and this last expression has the proper factor `2^{(k+1)/2}-1`; contradiction.

It remains that `k>=4` and `4|k`. All expressions (6) are `1 mod 5`, so they cannot disappear into a factor of 5.

If `5|k`, let `y=2^{k/5}`. Then

\[
q_0=y^{10}-y^5+1
\]

has the proper divisor `y^2-y+1>1`. The divisibility follows by reducing modulo `y^2-y+1`, where `y^3=-1` and `y^6=1`. Thus `q_0` is composite.

If `5∤k`, use the following exact modular table:

| `k mod 20` | `j` | forced divisor of `q_j` |
|---:|---:|---:|
| 4 | 1 | 11 |
| 8 | 4 | 11 |
| 12 | 5 | 11 |
| 16 | 4 | 11 |

The formula (6) and `2^10=1 mod 11` prove each entry. In every case `j<k`, `q_j>11`, and `q_j` is an obligatory unary prime label. This is again a contradiction.

This proves the theorem without requiring a new formal compilation or any bound on the original forest size or depth.

## 4. The m=2 theorem is also a direct consequence of Graham

The preceding proof is useful as an elementary local certificate, but its classification conclusion must **not** be presented as a new result beyond the classical squarefree-odd-part theorem.

From (2), when `m=2`,

\[
F(Q)<5/4<4/3.
\]

Thus 3 is not in `C(Q)`. Adjoin the separate leaf 3, and put

\[
N=2^{2t}\,5\,3\prod_{p\in C(Q)}p.
\]

All odd prime factors of `N` are distinct. The binary source is `2^{2t}+1=5Q`, the five source is `5+1=6`, and the new row for 3 is `3+1=4`. Using `QF(Q)=2^{2t-2}`, the exact E balance follows; equivalently `N` is unitary perfect with squarefree odd part. Graham's theorem gives `N∈{6,60,87360}`. Since `2t>=6`, the only possibility is `N=87360`, hence `2t=6` and `t=3`.

The signed-half proof above is therefore an independent elementary reproof of this local corollary. Its forest-to-unary step is a useful explanation of the mechanism, but the resulting classification is not historically new.

## 5. Direct odd-base extension and what is inherited

If `m>=3` is odd, the leaf exponents are distinct odd primes `h>m`, hence `h>=m+2`. Partition the complete forest into upward paths starting at distinct leaves. Every upward step satisfies `p_parent>=2p_child-1`, so a path starting at leaf `2^h-1` contributes at most `1/(1-2^{1-h})`. Therefore, with `x=2^m>=8`,

\[
F(Q)\le\frac1{1-2/(3x)}.
\]

But for every odd `t>=3`,

\[
(1+x^{-1})(1-2/(3x))>1+x^{-t}.
\]

For example, subtract `1+x^{-3}` from the left side: the difference is `(x^2-2x-3)/(3x^3)>0` for `x>=8`. This contradicts (2). Thus no such local pure quotient exists for odd `m>=3`.

The arithmetic is the same as old divisibility-transfer M1. The difference in hypotheses is that local purity plus the inherited pure-forest theorem yields (2), without requiring two genuine E balances.

For every even `m>=2`, the same path-tail comparison forces the leaf `2^{m+1}-1`: if absent, every leaf exponent is at least `m+3`, giving `F(Q)<=1/(1-1/(3x))`, whereas

\[
(1+x^{-1})(1-1/(3x))>1+x^{-3}.
\]

Consequently `m+1` must be prime. This is the inherited prime-power leaf lemma, now applied to arbitrary odd quotient index using (2). It does not alone classify the remaining bases divisible by 4.

## 6. Independent check of the alternative pure-forest bound

The recently proposed simpler estimate is also valid, but is weaker than the pre-existing bound in source 1 and should not be labeled a new `F<2` theorem.

If a pure forest contains 3, follow its entire unique ancestor path to its root. The first parent is either 11 or at least 23: 5 is not an ordinary label and 17 would supply `3^2`. After `3 -> 11`, the next parent is either 43 or at least 87, since 21 and 65 are composite. After `3 -> 11 -> 43`, a further parent has the form `43A-1` with even `A>=2`. For `A=2,4,8,10,12`, the values are composite. For `A=6`, the value 257 has row `258=2*3*43`, duplicating the supply of 3 already present at 11. Hence a further parent is at least 601.

The unrestricted upward path bound from `q` is `(q+1)/(q-1)`. Thus the entire 3-path contributes at most

\[
\frac43\frac{12}{11}\frac{44}{43}\frac{602}{600}=\frac{112}{75}.
\]

The shorter alternatives are at most `4/3`, `16/11`, and `64/43`, all smaller. Deleting the **entire** 3-to-root path leaves a complete 3-free pure forest: the off-path child subtrees become complete separate components, and no retained vertex loses a descendant. Consequently

\[
F\le\frac{112}{75}U_0
=\frac{2456721293312}{1234821107835}<2.
\]

Deleting only a proper prefix of the path would not justify the same completeness assertion; the full path is essential.

## 7. Executed independent checks

`independent_check.py` uses only the Python standard library, exact trial division, integer arithmetic, and `fractions.Fraction`. It imports no previous checker.

Executed result: **PASS**.

| Check | Count |
|---|---:|
| Exact quotient height-normalization controls | 360 |
| Odd-base abundance comparisons | 750 |
| Signed-factor and half-height controls | 498 |
| Forced unary leaf/composite certificates | 500 |
| Fully factored local quotient closures | 34 |
| Legal increment orderings with exact disjoint-forest / charge-sum checks | 10 |
| Binary sources individually factored and checked | 36 |

The 500 certificates split into 250 odd-`k` leaf factorizations, 200 modular-11 witnesses, and 50 fifth-power factorizations. The actual finite quotient list has pure admissible pairs exactly `(1,3),(1,5),(1,7),(2,3)` within the stated tested ranges. Only one admitted ordering has more than one increment. The admitted sources in the range `1<=a<=36` are `a=1,2,6,10,18,22`; none has dyadic part at least 4. The high-dyadic corollaries therefore have no nonempty actual-source instance in this particular finite test and are justified by the mathematical argument, not by that empty class. The universal m=2 conclusion rests on §3, not on the finite list.

No H2 instance is certified or ruled out by a finite exhaustion here. No new kernel check was run. There is no statement that every locally legal pure quotient embeds into an arbitrary prescribed denominator source; §4 supplies a special completion only for m=2.

## 8. Preliminary audit of the parent's all-base packet localization

This section records an independent logical audit of the proposed extension, not a claim of new packet arithmetic. Let `m=b u`, where `b=2^k>=4` and `u` is odd. The quotient factors into the cyclotomic packets indexed by `d|ut`, `d∤u`. Since the **quotient itself** is ordinary-admissible and pure, these packet forests are mutually disjoint and pure even when the denominator source is not known admissible. Their abundance factors are each at most

\[
F(Q_{m,t})<1+2^{-m}\le17/16.
\]

For a new packet with positive radical sign `mu(rad d)=+1`, its normalized cyclotomic factor `R>1` is bounded above by a constant less than `4/3` using the inherited Mobius-product estimate. Pure cancellation makes `R F` a positive integral dyadic power strictly greater than one. Hence `F>=2/R>3/2`, contradiction. In particular any two-prime new radical packet is impossible.

A newly introduced prime `q∤u` produces the squarefree packet `(2^{bq}+1)/(2^b+1)`. For `b>=8`, the inherited forced-leaf/forced-parent congruences exclude it. For the omitted boundary `b=4`, the existing selected-smallest-child pure path caps give

\[
F\le
\frac{8192}{7791}\frac{8192}{8127}\frac{4096}{4095}\frac{49152}{49151}
=\frac{4503599627370496}{4248038789094555}
<\frac{256}{241}.
\]

But its exact pure abundance is `(1+1/16)/(1+16^{-q})>=256/241`. The rational comparison was checked independently. Thus no newly introduced prime is possible.

For completeness, the two small selected-path caps needed here have a direct paper check, independent of rerunning the older finite path computation. In a 3-free pure forest all vertices are `1 mod3`, so every row exponent is odd. Select the smallest child at each nonleaf. On a selected path, a branching successor of `p` is at least `2p(p+2)-1`.

For the path from 31: if 61 is absent, the next possible unary successor is at least 991, because `247=13*19`; a branching successor is even larger. This gives `512/495`. If the path begins `31,61` but does not continue to 487, the next successor is at least 1951, because `121=11^2`; this gives `1024/975`. If it begins `31,61,487`, the next successor is at least 15583: `973=7*139` and `3895=5*779` are composite, and the next odd exponent is 5. Its initial product is `512/487`, so the final bound is

\[
\frac{512}{487}\frac{15584}{15582}=\frac{8192}{7791},
\]

larger than the other two bounds. The branching lower bounds at 31, 61, and 487 exceed the corresponding unary thresholds.

For the path from 127, the first three odd-exponent successors are composite: `253=11*23`, `1015=5*203`, `4063=17*239`. Hence the next successor is at least 16255; the branching lower bound also exceeds it. Thus

\[
\frac{128}{127}\frac{16256}{16254}=\frac{8192}{8127}.
\]

The 8191-leaf bound is the unrestricted `4096/4095`. Remaining pure leaves have distinct odd prime exponents at least 17, whose path factors are bounded in product by `49152/49151`. This verifies the entire b=4 envelope without an unspecified exhaustive primality computation.

It follows that any surviving `u` has only one prime factor: otherwise, increasing the multiplicity of a prime `q` creates a new positive-radical packet by adjoining a distinct old prime `r`. Consequently `u=q^j`, `j>=1`, and `t=q^l`, `l>=1`.

For `q=3`, a new tripling layer at `M=b3^i>=12` has exact height `2M`. Every leaf has exponent greater than `M`, so the forest has one leaf and is a pure unary path. The old forced-word/modular-11 obstruction applies since `5∤M` and `M>=10`. Hence `q>=5`.

For `q>=5`, the alternating-layer argument is exactly the old M2 mechanism. If `k` is odd, each even layer index `i` has `bq^i=2 mod3`, forcing a composite leaf exponent. If `k` is even and `q≠5`, each even index has `bq^i=±1 mod5`, which forces either a composite leaf exponent or a parent divisible by 11. If `k` is even and `q=5`, each odd index is `2 mod3`. Thus two consecutive new indices cannot both be pure, and `l=1`.

The necessary filters match old M2: for odd `k`, `j` is odd and `q=2 mod3`; for even `k` with `q≠5`, `j` is odd and `q=2 or 3 mod5`; for even `k` with `q=5`, `j` is even. For a fixed base `m`, this leaves at most one possible odd multiplier, determined by its unique odd prime divisor. Existence of any surviving case is not asserted.

The extension removes genuine-E and denominator-compatibility hypotheses from the packet argument and includes `b=4`. It does **not** supply an upper bound on the odd multiplier for arbitrary positive budget, nor does it establish a new general finiteness theorem. The parent's final integrated statement should be audited separately after its exact quantifiers and boundary cases are written.

## 9. Independent review of the m=1 boundary proof

The complete file `BASELINE_ONE.md` by `/root/recent_audit`, §§1–6, was read independently. **Verdict: PASS.**

Its exact normalization forces `4/3<=F<3/2`, hence the actual leaf 3 is present and leaf 7 is absent. Removing the full path from 3 to its root leaves a complete 3-free pure forest. The four cases for the initial path are exhaustive: first parent neither 11 nor 23; first parent 23; beginning `3,11` but not `3,11,43`; beginning `3,11,43`.

The mod-3 argument correctly determines the parity of unary dyadic exponents: all vertices other than 3 and its unique parent are `1 mod3`, while the parent is `2 mod3`. All side-child subtrees are complete and cannot reuse 3 or 7, so their labels are at least their smallest possible actual leaves. The lower bounds 31 and, in the final case, 8191 are justified. The exclusions of leaf 31 after `3,11` and leaf 127 after `3,11,43` follow from the exact partial abundance exceeding `3/2`.

The largest of the four resulting rational upper bounds is

\[
\frac{4294967296}{2867850279}<\frac{1024}{683},
\]

where the right side is the required abundance at `t=11`. Thus all odd `t>=11` are excluded uniformly. The remaining `t=9` has source factor `3^2`, and `t=3,5,7` have the stated pure paths. No step silently assumes that the forest was unary from the outset.

The comparison with historical results remains limited: this is an extension of the recorded local path classification to complete forests at the m=1 boundary. It is not a claim of historical priority beyond the sources actually compared.

## 10. Charge lower bounds for an individual quotient

Assume the integrated all-base pure-quotient classification summarized in §§2–5 and §8, including the separately reviewed m=1 boundary. Its decisive consequence is:

> Every nontrivial ordinary-admissible quotient of zero five-charge has a **prime** odd multiplier. For a fixed base at least 2, there is at most one possible zero-charge multiplier. At bases odd and at least 3, or congruent to 2 modulo 4 and at least 6, none is possible.

Let now `Q_{m,t}` be ordinary-admissible with arbitrary nonnegative charge `W`. Write its odd multiplier as an ordered product of primes, with multiplicity,

\[
t=q_1\cdots q_r,\quad s_0=1,\quad s_i=q_1\cdots q_i,
\qquad r=\Omega(t).
\]

Then

\[
Q_{m,t}=\prod_{i=1}^r Q_{m s_{i-1},q_i}. \tag{7}
\]

Because the full product is ordinary-admissible, the complete ordinary forests of these factors are pairwise disjoint and their union is the forest of `Q_{m,t}`. Ordinary roots cannot overlap, and a shared descendant would give a repeated supplier at the largest common vertex. The source valuations of 5 add even if 5 occurs in more than one factor. Thus, exactly,

\[
W=\sum_{i=1}^r W_i. \tag{8}
\]

Two adjacent weights cannot both be zero: merging their two factors would yield a pure admissible quotient with the composite multiplier `q_i q_{i+1}`, contrary to the classification. If `p` weights are positive and `z` are zero, then `z<=p+1` and `p<=W`. Hence

\[
\boxed{\Omega(t)\le2W+1.} \tag{9}
\]

Further conclusions use an ordering chosen for the proof; no claim is made that every ordering has all positive increments.

| Base / support condition | Necessary charge bound |
|---|---:|
| `m>=3` odd, or `m>=6` with `m=2 mod4` | `Omega(t)<=W` |
| `m=1` or `m=2` | `Omega(t)<=W+1` |
| `4|m` and the odd part of `mt` has at least two distinct prime factors | `Omega(t)<=W` |
| `m` is a power of 2 at least 4, `t=q^r` | `r<=2W` |
| `m=bq^j`, `b>=4` a power of 2, `t=q^r` | `r<=2W+1` |

For the third row: if the old odd support already has two primes, every increment is positive. If it has one prime `q`, take a different new prime first; this first step cannot be a zero-charge same-prime extension, and all later bases have at least two primes in their odd support. If the old support is empty, take two distinct new primes first. The initial step at a dyadic base is positive, the different-prime second step is positive, and all subsequent steps are positive. For the fourth row, the first increment is positive and no two adjacent increments vanish, so `z<=p`.

These are lower bounds on the charge required **inside one candidate quotient**, rather than pairwise-incompatibility bounds on a family. They do not upper-bound `t`: a single arbitrarily large prime has `Omega(t)=1`.

## 11. Consequences for a full ordinary-admissible binary source

Let `2^a+1` itself be ordinary-admissible, with total five-charge `X`, without assuming an E balance. Put `a=b u`, with `b` a power of two and `u` odd.

If `b=2`, the baseline source is 5, with empty ordinary closure and charge exactly one. Therefore the relative quotient has exact charge

\[
W(Q_{2,u})=X-1.
\]

This remains true if `5|u`: extra source valuations of 5 belong to the quotient. The first increment may vanish only when its multiplier is 3, and all later bases are `2 mod4` and at least 6. Therefore

\[
\boxed{\Omega(u)\le X.} \tag{10}
\]

If `u` has any prime divisor other than 3, choose it first. Every increment is then positive, giving

\[
\boxed{\Omega(u)\le X-1\qquad(u\text{ not a power of }3).} \tag{11}
\]

The phrase in parentheses excludes `u=1` under the convention that 1 is `3^0`; the precise hypothesis is that a prime divisor other than 3 exists.

If `b>=4`, let `X_b` be the charge of the baseline source `2^b+1`. Full-source admissibility implies baseline admissibility. For `b=4`, the baseline 17 is already inadmissible because `17+1` contains `3^2`, so this case never occurs. For `b>=8`, a pure baseline would have

\[
F\ge\frac{2^{b+1}}{2^b+1}\ge\frac{512}{257},
\]

contrary to the inherited pure-forest constant less than 1.964597. Thus `X_b>=1`. The old and quotient forests are complete and disjoint, giving

\[
W(Q_{b,u})=X-X_b.
\]

The first increment at a dyadic base cannot vanish. Consequently

\[
\boxed{\Omega(u)\le2(X-X_b)\le2X-2.} \tag{12}
\]

If `omega(u)>=2`, the all-positive ordering gives the stronger bound

\[
\boxed{\Omega(u)\le X-X_b\le X-1.} \tag{13}
\]

For `u=1`, the relative forest is empty and both its charge and `Omega(u)` are zero. All formulas retain their intended meaning. These statements are compatible with both parities of the five-source exponent when embedded in E, because no parity of that other exponent was used.

The comparisons with older bounds on `Omega` require the parent's historical audit. The packet arithmetic itself is inherited; the exact local decomposition and the removal of E assumptions must be stated separately from claims of improved constants or scope.

**Signed:** `/root/literature_audit`, independent mathematical and finite-arithmetic review, 2026-12-07 JST.
