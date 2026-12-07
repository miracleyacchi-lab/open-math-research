# Prescribing a fixed prime forest while its supplying source prime escapes

Date: 2026-12-07. Repository baseline: `1762870128a1b99e1c045990fb5279046d46560a`.

## 1. Status and precise purpose

The original H2 has **not** been proved. In particular, this note gives neither a uniform upper bound for `a` nor an infinite family satisfying H2. The new item is a prescribed-core extension of the existing `local-root-witness-obstruction-20261207/PROOF.md` construction. It uses the same Chebotarev and squarefree-shift argument, with additional Chinese remainder conditions that attach an arbitrary fixed finite ordinary prime forest below an unbounded genuine prime parent.

The extension addresses a particular failed inference in the fixed-`e` overlap approach: fixing the labels and complete rows of a finite low-prime forest does not, on its own, bound the label or multiplicative order of a prime supplying that forest. The supplier can be an actual prime divisor of `2^a+1` for an exponent satisfying every literal H2 condition on `a`. Completing the other children and both whole sources is still essential; this construction does not accomplish it.

No priority claim is made. The new mathematical content relative to the named inherited construction is the ability to retain a prescribed finite closed forest, rather than requiring every immediate ordinary child of the new root to be above a cutoff.

## 2. Target and inherited gap

The exact target is the file

`Erdos1052/Reports/source-completion-review-20261207/TARGET_H2.txt`,

with identifier

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

In the branch under consideration a unitary perfect integer would have the form

\[
n=2^a5^e\prod_{p\in P}p,
\qquad
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.                 \tag{E}
\]

Here the ordinary prime labels in `P` are distinct and different from 2 and 5. H2 requires `e≥41`, both parities of `e` with the stated modular restrictions, and asks for a uniform bound on `a`. Its literal restrictions involving `a` are

\[
a\not\equiv3,5\pmod6,\quad
a\not\equiv5\pmod {10},\quad
a\not\equiv7\pmod {14},
\]

and

\[
a\not\equiv2^r\pmod {2^{r+1}}
\]

for

\[
r\in\{2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
21,22,23,25,26,27,28,29,30,31,32\}.
\]

Every ordinary row is the complete factorization

\[
p+1=2^{h_p}5^{w_p}\prod_{q\text{ child of }p}q.
\]

Under (E), each ordinary prime has exactly one incoming source or row supplier. Repeated factors or multiple suppliers are forbidden. Children are smaller than their parent. Both complete sources `2^a+1` and `5^e+1` must be retained.

The previously proved canonical-closure criterion says that simultaneous weak budgets `B_2≥a+1` and `B_5≥e` already imply (E). Thus the global missing statement remains

\[
\exists A_0\ \forall(a,e)\text{ in the target filters},\quad
a>A_0\Longrightarrow B_2\le a\ \text{or}\ B_5\le e-1. \tag{G}
\]

At fixed `e`, the complete five-source forest and the transfer `X=e-W(D_5)` are fixed. The existing approximate-overlap argument needs the extra quantitative condition

\[
2^{a_j/2}\limsup_k\bigl(F(D_j\setminus D_k)-1\bigr)\longrightarrow0. \tag{AI}
\]

`leaf-retention-20261207/PROOF.md` derives low-leaf persistence from (AI); it does not derive (AI) from low-leaf persistence. `low-leaf-order-hull-20261206/PROOF.md` shows that a fixed low leaf can have ancestors of unbounded binary order if `a` escapes. It does not bound that leaf's supplying parent. The construction below tests precisely this latter missing implication.

## 3. Prescribed-core extension

### Definition

A finite **ordinary prime forest** `C` here means a nonempty finite set of genuine primes outside `{2,5}` such that the complete ordinary part of every `q+1`, `q∈C`, is squarefree and belongs to `C`, and no ordinary label in `C` has more than one incoming row supplier in `C`. The edges are from a prime to its ordinary children. A root of `C` is a label with no incoming row supplier inside `C`.

Assume `3∉C`. Completeness then implies every label of `C` is `1 mod 3`: a prime congruent to `2 mod 3` would have child 3. Let

\[
R=\prod_{q\text{ a root of }C}q.
\]

The root product, rather than the product of all labels of `C`, is what must be supplied once by a new parent. Supplying every old label would create collisions at the internal vertices.

### Proposition

Fix such a forest `C`, an integer `B≥max(7,max C)`, and a positive odd integer `w`. Choose a fixed prime `t>B` with `t≡2 mod 3`. There are infinitely many genuine primes `p`, with `p` and the integers `d` below unbounded, for which:

1. `p≡3 mod 8`, `p≡4 mod 9`, and
   \[
   p+1=4\cdot5^w R J,
   \]
   where `J` is squarefree and every prime factor of `J` exceeds `B`.
2. Each root of `C` occurs exactly once in the complete factorization of `p+1`; no nonroot label of `C` occurs in `p+1`. Thus the complete prescribed forest `C` is attached below the new parent without any immediate collision with `C`.
3. `(p−1)/2` is squarefree and
   \[
   \operatorname{ord}_p(2)=2d,
   \]
   where `d` is odd and squarefree and all prime factors of `d` exceed `B`. Also `t∤d`.
4. Set
   \[
   a=\begin{cases}
   d,&d\equiv1\pmod3,\\
   td,&d\equiv2\pmod3.
   \end{cases}                                      \tag{1}
   \]
   Then `a` is odd and squarefree, `a≡1 mod 6`, all prime factors of `a` exceed `B`, every literal H2 restriction on `a` holds, and
   \[
   p\mid 2^a+1,\qquad p\mid\Phi_{2d}(2).
   \]

The correction in (1) is necessary: `3∤d` by itself does not imply `d≡1 mod 6`.

### Proof: congruences

Impose the following pairwise compatible conditions:

\[
\begin{array}{rll}
p&\equiv3&\pmod8,\\
p&\equiv4&\pmod9,\\
p&\equiv5^w-1&\pmod {5^{w+1}},\\
p&\equiv q-1&\pmod {q^2}\quad(q\mid R),\\
p&\equiv2&\pmod q\quad(7\le q\le B,\ q\text{ prime},\ q\nmid R),\\
p&\equiv2&\pmod t.
\end{array}                                       \tag{2}
\]

Their modulus is

\[
M=8\cdot9\cdot5^{w+1}
\prod_{q\mid R}q^2
\prod_{\substack{7\le q\le B\\q\text{ prime},\ q\nmid R}}q\cdot t.
\]

The Chinese remainder theorem gives one reduced class `r mod M`, with `r≡1 mod 3`. These congruences force

\[
v_2(p+1)=2,\quad v_5(p+1)=w,\quad
v_q(p+1)=1\ (q\mid R),\quad v_3(p-1)=1.
\]

No other prime at most `B` divides `p+1`; no prime from 5 through `B`, and neither `t` nor a root of `C`, divides `p−1`. In particular the new row supplies precisely the roots of `C` among the old labels.

### Proof: compatible cubic splitting and positive density

Let `K` be the splitting field of `x^3−2`. The polynomial is Eisenstein at 2 and has nonsquare discriminant `−108`, so `Gal(K/Q)=S_3`. The maximal abelian subextension of `K` is `Q(ζ_3)`.

For every multiple `m` of `M`,

\[
K\cap\mathbb Q(\zeta_m)=\mathbb Q(\zeta_3),\qquad
[K\mathbb Q(\zeta_m):\mathbb Q]=3\varphi(m).          \tag{3}
\]

Indeed the intersection is an abelian Galois subextension of the `S_3` extension, hence contained in its unique quadratic subfield, and `3|m` includes that quadratic field in the intersection.

For a reduced residue `b mod m` with `b≡1 mod 3`, the automorphisms `id_K` and `ζ_m↦ζ_m^b` agree on the intersection in (3). Their pair gives a singleton conjugacy class in the compositum group: the first coordinate is the identity and the second lies in an abelian group. The unconditional Chebotarev density theorem therefore gives

\[
\#\{p\le x:p\equiv b\pmod m,\ p\text{ splits completely in }K\}
\sim\frac{\operatorname{Li}(x)}{3\varphi(m)}.          \tag{4}
\]

For these primes, 2 is a cube modulo `p`.

It remains to remove square factors from `J` and `(p−1)/2`. Conditions (2) already do this at every prime dividing `M`. For fixed `Q`, exclude `p≡±1 mod q²` for every prime `q≤Q` not dividing `M`. Applying (4) to the finitely many allowed classes gives the asymptotic coefficient

\[
\delta_Q=\frac1{3\varphi(M)}
\prod_{\substack{q\le Q\\q\nmid M}}
\left(1-\frac2{q(q-1)}\right).                       \tag{5}
\]

All factors in this product have `q≥7`. Its infinite limit is positive, since

\[
\prod_{\substack{q\text{ prime}\\q\nmid M}}
\left(1-\frac2{q(q-1)}\right)
\ge 1-\sum_{n\ge7}\frac2{n(n-1)}=\frac23.             \tag{6}
\]

For completeness, passage from the finite sieve to squarefreeness uses a tail bound, not an assumption of independence for infinitely many congruences. For `Q<q≤x^{1/4}`, Brun–Titchmarsh gives, for each sign,

\[
\pi(x;q^2,\pm1)
\le\frac{2x}{q(q-1)\log(x/q^2)}
\le\frac{4x}{q(q-1)\log x}.
\]

Consequently the union of the two-sign exclusions in this range has size at most `8x/(Q log x)` for integral `Q`. For `x^{1/4}<q≤sqrt(x+1)`, counting all integers in the two residue classes gives

\[
\sum_q 2\left(\frac{x+1}{q^2}+1\right)
=O(x^{3/4}+\sqrt x)=o(\operatorname{Li}(x)).
\]

First let `x→∞` for fixed `Q`, then `Q→∞`. The surviving primes have the genuine positive prime-counting density coefficient

\[
\delta=\frac1{3\varphi(M)}
\prod_{q\nmid M}\left(1-\frac2{q(q-1)}\right)
\ge\frac2{9\varphi(M)}>0.                            \tag{7}
\]

This proves simultaneous squarefreeness and infinitely many primes. No GRH or assertion about primitive roots has been used.

### Proof: the binary order and the exponent filters

Since `p≡3 mod 8`, the supplementary quadratic reciprocity formula gives `(2/p)=−1`. Since `v_2(p−1)=1`, the order of 2 has exactly one factor 2. Since 2 is a cube and `v_3(p−1)=1`, that order is not divisible by 3. Squarefreeness of `(p−1)/2` now gives `ord_p(2)=2d` with `d` odd and squarefree. All possible prime factors of `d` at most `B` were removed in (2); also `t∤d` because `p−1≡1 mod t`.

Definition (1) multiplies `d` by an odd factor that is `2 mod 3` exactly when needed. It follows that `a≡1 mod 6`, that `a` remains squarefree, and that every prime factor of `a` exceeds `B≥7`. Thus `5∤a`, `7∤a`; the mod-10 and mod-14 exclusions hold. All power-of-two exclusions hold because `a` is odd. The mod-6 exclusions hold by construction.

The element `2^d` has order 2 modulo the prime `p`, so `2^d≡−1 mod p`. Since `a/d` is odd, `2^a≡−1 mod p`. The exact order `2d` also gives `p|Φ_{2d}(2)`; here `p∤2d`, as `2d|p−1`.

Finally `d` is unbounded on this infinite prime set. Otherwise all these primes would divide the fixed nonzero integer `∏_{1≤j≤D}(2^j+1)` for some fixed `D`, which has only finitely many prime factors. Consequently `a` is unbounded as well. This completes the proposition.

## 4. What the proposition does and does not obstruct

The entire finite forest `C` retains its labels and all its rows. Nevertheless there are arbitrarily large prime labels `p` that can supply its roots in a single exact immediate row, and those labels are genuine binary-source prime divisors at admissible exponents. Therefore no bound for such a parent follows from the fixed core, fixed `w`, and the literal `a` filters alone.

Different such parents are **alternatives in different candidates**. Two of them cannot supply the same root of `C` simultaneously in a unique-supply forest. This proposition is not an assertion that the alternative parents coexist in one forest.

The additional immediate children are the prime factors of `J`. Their full descendant closures are uncontrolled in the infinitude proof. They may contain 3, collide with `C`, collide with each other, or contain repeated ordinary factors. Their additional five-charge is not bounded here. Neither the complete factorization of `2^a+1` nor the five-source `5^e+1` has been prescribed. The proposition does not assert `v_p(2^a+1)=1`, although the finite controls below happen to satisfy it. There is no parameter `e` in the proposition and no fixed-`e` H2 sequence has been constructed.

It follows that this is not a counterexample to (AI) for actual solutions, and it is not a counterexample to the desired global budget obstruction (G). It isolates why a proof must use full source/descendant completion or a quantitative additional constraint.

### The square-scale limitation is substantial

The proposition also does not impose `p>2^{a/2}`. One can quantify this limitation without analytic number theory. For any fixed `λ>0`, every prime `p≤x` with

\[
\operatorname{ord}_p(2)\le\lambda\log_2 p
\]

divides

\[
Z_x=\prod_{1\le m\le\lfloor\lambda\log_2 x\rfloor}(2^m-1).
\]

Since `log_2 Z_x≤L(L+1)/2`, where `L=floor(λ log_2 x)`, there are at most `O_λ((log x)^2)` such primes. If `p|2^a+1` and `p>2^{a/2}`, then

\[
\operatorname{ord}_p(2)\le2a<4\log_2p.
\]

Thus the primes in this extra square-scale range form at most a polylogarithmic exceptional subset up to `x`. The positive-density construction in (7) cannot by itself establish infinitude in that exceptional subset. Almost all primes furnished by (7), with their chosen `a`, fail the extra square-scale inequality. This does not claim that every H2 source root must satisfy that inequality; it explains why the present local construction cannot replace the quantitative work in the overlap argument.

## 5. Exact finite controls and one completely expanded local tree

The accompanying search program is `continuation_prescribed_core_check.py`; its complete output is `continuation_prescribed_core_check.json`. These files are finite sanity controls for the proposition, not evidence that H2 has an infinite family.

The search retained five primes in each of these configurations:

| Fixed forest `C` | `B` | `w` | Roots supplied by the new row |
|---|---:|---:|---|
| `{7}` | 7 | 1 | `7` |
| `{7}` | 11 | 1 | `7` |
| `{7,13}` with `13→7` | 13 | 1 | `13` |
| `{19}` | 19 | 1 | `19` |
| `{7}` | 7 | 3 | `7` |

In total 279 progression terms were examined, 25 controls retained, and 215 primes recursively certified. All 25 satisfy the exact immediate-row and order conditions and all literal `a` filters. All 25 also happen to have `v_p(2^a+1)=1`, verified by modular exponentiation modulo `p²`. Only one has a completely expanded one-root ordinary closure that is both collision-free and 3-free. The other examples make the uncontrolled completion issue visible, rather than hiding it.

The successful fully expanded **local** tree has

\[
p=12187121179,\quad d=2031186863,\quad
t=17,\quad a=34530176671,
\]

and contains the fixed core `13→7`:

\[
\begin{array}{rcl}
12187121179+1&=&2^2\cdot5\cdot13\cdot46873543,\\
46873543+1&=&2^3\cdot79\cdot74167,\\
74167+1&=&2^3\cdot73\cdot127,\\
73+1&=&2\cdot37,\\
37+1&=&2\cdot19,\\
19+1&=&2^2\cdot5,\\
79+1&=&2^4\cdot5,\\
127+1&=&2^7,\\
13+1&=&2\cdot7,\\
7+1&=&2^3.
\end{array}
\]

All ten labels are prime and `1 mod 3`; every nonroot label has exactly one supplier. This one-root forest has `H=27`, `W=3`, and

\[
F=\frac{2^{27}5^3}{12187121179}.
\]

It is not the whole binary-source forest for `a=34530176671`. The other prime factors of `2^a+1`, their rows, and the complete five-source remain unspecified. In particular this example cannot be used as an H2 solution or as a fixed-transfer escaping family.

### Certification scope

SymPy only proposes factors and candidate primes. Every prime used in a retained record is subsequently supported by a recursive full Lucas certificate: a complete certified factorization of `n−1` and a base whose order modulo `n` is `n−1`. The record verifier checks `b^(n−1)=1 mod n` and `b^((n−1)/q)≠1 mod n` for every prime `q|n−1`; this proves primality because that order forces `φ(n)≥n−1`. The final certificate replay uses integer arithmetic and modular exponentiation without a primality oracle. A separate standard-library replay is provided as `continuation_prescribed_core_verify.py`.

This certification establishes the recorded finite arithmetic. The infinitude result is the proof in Section 3; it is not inferred from the 25 examples.

## 6. Other directions checked and duplicate control

The inherited collision-weight inequality in `supply-and-anchors-20261204/COLLISIONS.md` is already stronger than the elementary attempt to weight every duplicated label separately. The genuine-prime unary tripling obstruction is already in `unsigned-packet-cover-20261204/PROOF.md` and the subsequent distributed-path work. They should not be reported as new results from this continuation.

A direct aggregate quadratic-character calculation for an even binary-source root also did not produce a fresh bound. If `p≡1 mod 4` is such a root and `q|p+1`, reciprocity gives `(q/p)=(-1/q)`. Substituting the complete row recovers its residue identity modulo 8. At the five source, multiplying `(5/p)` over source primes similarly recovers the original source identity modulo 5. This disposes of that particular aggregation, not all possible uses of reciprocity or higher characters.

The signed charged-root cores in `signed-charge-cores-20261204/PROOF.md` force root orders, but do not bound a charged root label. The prescribed-core extension reinforces the need to distinguish a forced order from a bound on the supplying prime.

## 7. Source and reading record

External analytic inputs actually used:

1. H. L. Montgomery and R. C. Vaughan, **The large sieve**, *Mathematika* 20 (1973), 119–134, Theorem 2, equation (1.10), printed p. 121. The exact Brun–Titchmarsh inequality used above is stated there; the paper proves it in §§3–6. [Author-hosted original PDF](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf), [DOI](https://doi.org/10.1112/S0025579300004708).
2. Ethan Simpson Lee, **The prime number theorem for primes in arithmetic progressions at large values**, *Quarterly Journal of Mathematics* 74 (2023), 1505–1533, Appendix A, equation (A1), for the unconditional asymptotic Chebotarev theorem. [Published article with Appendix A](https://academic.oup.com/qjmath/article/74/4/1505/7240642?searchresult=1), [DOI](https://doi.org/10.1093/qmath/haad031). The article also discusses conditional explicit versions; only the unconditional asymptotic statement (A1) is used here.

The following repository files were read in full for this branch of the continuation (paths relative to `Erdos1052/Reports/`):

- `source-completion-review-20261207/TARGET_H2.txt` and `GLOBAL_SOURCES.md`;
- `global-budget-20261204/PSEUDOFOREST_BALANCE.md`, `EVEN.md`, and `README.md`;
- `signed-charge-cores-20261204/PROOF.md`;
- `supply-and-anchors-20261204/COLLISIONS.md`;
- `unsigned-packet-cover-20261204/PROOF.md`;
- `approximate-overlap-20261206/PROOF.md`;
- `leaf-retention-20261207/PROOF.md`;
- `low-leaf-order-hull-20261206/PROOF.md`;
- `local-root-witness-obstruction-20261207/PROOF.md`;
- `nested-band-packing-20261207/PROOF.md`.

Additional repository searches and partial reads checked related core-packet, distributed-path, and denominator work. This is a scoped reading record, not a claim to have read every paper or every archived repository file. The original H2, arbitrary fixed-`e` finiteness without an overlap hypothesis, and the full-source obstruction (G) remain open in this note.
