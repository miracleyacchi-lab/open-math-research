# Assigned H2: direct attempt on bounded X and the signed fixed-e branch

2026-12-07 JST. This note records a direct proof attempt, the exact arithmetic it establishes, and the point where it does not close the assigned H2 proposition. It does **not** present a conditional result as a proof of the requested absolute bound.

## 1. Required conclusion and unchanged domain

The assigned target is the literal proposition

    Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.

It asks for a finite absolute bound on a=v2(N), under the saved H2 assumptions, including e=v5(N)>=41 and the listed congruence exclusions. Even e is included. The necessary exact balance is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p, \tag{E}
\]

where P consists of distinct ordinary primes other than 2 and 5. Let D2,D5 be their complete intrinsic source forests and

\[
X=v_5(2^a+1)+\sum_{D2}v_5(p+1),\qquad
Y=\sum_{D5}v_2(p+1).
\]

At fixed e, the entire D5 is fixed, and hence X,Y and T=5^X/2^Y are fixed. Bounded X permits extraction of fixed e by the inherited five-side theorem. The task here was to prove finiteness of the arbitrary fixed-e binary forests, especially a=2 mod4, without assuming nesting or a small-loss condition.

The recent signed antichain and approximate-inclusion closures do not already prove this conclusion. The surviving family can be an antichain with substantial, source-dependent losses. The signed true-root lower bound and the quarter-scale migration alternative describe precisely such losses; neither prohibits them.

## 2. The exact signed gcd calculation

For odd s>=1 define

\[
A_s^\epsilon=2^s+\epsilon2^{(s+1)/2}+1,
\qquad \epsilon\in\{+1,-1\},
\]

and the completely multiplicative sign

\[
\chi(r)=(-1)^{(r^2-1)/8}\quad(r\text{ odd}).
\]

The two A factors are coprime and multiply to 2^{2s}+1. For odd r,

\[
A_g^\eta\mid A_{gr}^{\eta\chi(r)}. \tag{1}
\]

Here is the elementary verification, retaining all sign information. Modulo A_g^eta put x=2^g and y=2^{(g+1)/2}. Then x+eta*y+1=0, y^2=2x, and x^2=-1. For r=1 or5 modulo8 the required polynomial reduces to x+eta*y+1. For r=3 or7 it reduces to -x-eta*x*y+1, which is zero because multiplying the first relation by x gives eta*x*y=1-x. Thus (1) holds as an integer divisibility statement, with no forest hypothesis.

Let s,t be any positive odd integers, g=gcd(s,t), r=s/g, u=t/g. The ordinary plus-power gcd identity gives

\[
\gcd(2^{2s}+1,2^{2t}+1)=2^{2g}+1.
\]

By (1), the two coprime factors A_g^+,A_g^- go into the corresponding, uniquely determined signs at each endpoint. Therefore

\[
\boxed{
\gcd(A_s^\epsilon,A_t^\delta)=
\begin{cases}
A_g^{\epsilon\chi(r)},&\epsilon\chi(r)=\delta\chi(u),\\
1,&\epsilon\chi(r)\ne\delta\chi(u).
\end{cases}} \tag{2}
\]

This is exact, including the possible powers of 5; it is not merely a radical equality. The common divisor must divide 2^{2g}+1, while the matching entire factor divides both endpoints and the opposite factor is coprime to the selected endpoint half. That proves equality.

For the canonical five-free and five-bearing factors

\[
B_s=A_s^{-\chi(s)},\qquad C_s=A_s^{\chi(s)},
\]

(2) yields

\[
\boxed{\gcd(B_s,B_t)=B_g,\quad
\gcd(C_s,C_t)=C_g,\quad
\gcd(B_s,C_t)=1.} \tag{3}
\]

These formulas extend the already used within-one-host signed divisor-intersection calculation to arbitrary indices. They are a straightforward arithmetic consequence of the old signed transport, not a claimed new finiteness theorem.

After extracting a constant value of chi(s) in a hypothetical sequence, opposite raw signed source factors are therefore coprime across every pair. The attempted proof was to use this to eliminate the migration term in the quarter-scale alternative.

## 3. Why source coprimality does not eliminate forest migration

The attempted inference fails at a specific point: an ordinary prime in both complete forests need not divide both source integers. It can be an internal vertex at one or both endpoints. The common intrinsic subtree is supplied by different ancestors in the different candidates. Coprimality of the two top integers says nothing directly about such a common internal subtree.

There is an exact finite local example which rules out treating canonical B/C ownership as a hereditary invariant of an ordinary row. The prime p=19213 has

\[
\operatorname{ord}_{19213}(2)=6404=4\cdot1601,
\qquad
19213\mid C_{1601}=2^{1601}+2^{801}+1.
\]

Its complete ordinary descendant component is

\[
19213+1=2\cdot13\cdot739,\qquad
739+1=2^2\cdot5\cdot37,
\]
\[
37+1=2\cdot19,\quad19+1=2^2\cdot5,
\quad13+1=2\cdot7,\quad7+1=2^3.
\]

All six displayed vertices are prime, every ordinary supply occurs once, and the total component five-charge is 2. Yet it contains the prime 13, which is the entire five-free source factor B_3. Moreover 13 does not divide 2^{3202}+1, since 3 does not divide 1601 and ord_13(2)=12. The B-root has genuinely become an internal child inside a C-root component, without duplicating its source supply at that new exponent.

The component and all modular/order claims are checked by exact trial division and modular arithmetic in the companion script. This is **not** asserted to be a full admissible binary source at a=3202, an exact E solution, or an H2 example. It does not disprove a possible stronger theorem about full fixed-phase E pairs. It does disprove the local hereditary-colour inference which would be needed to obtain that theorem merely from (3) and row closure.

Even stabilization of the finite charged-label set would not repair this step by itself. A migrated complete subtree can be pure, with its charged ancestors elsewhere. For example the transported subtree {13,7} in this component is pure. Bounded X controls the number of positively charged rows, not the number of such pure subtrees or the new ancestors which attach them.

Thus the following is the precise missing assertion for the proposed signed-gcd route:

> Prove, from the full exact E equations and fixed ordered signed phases, a bound or exclusion for shared internal subtrees of opposite canonical halves.

No such assertion was established. Equation (3) supplies it only for primes which are true roots at both endpoints.

## 4. The exact common-core equations do not produce a new coprime pair

For arbitrary fixed-e solutions let I=D2 intersect D2', R_I its induced root product, and

\[
d=Y+H(I),\qquad k=X-W(I),\qquad
\Delta=5^kR_I-2^d>0.
\]

The previous common-core identity is exact:

\[
J_a=1+(2^a+1)(F(D2\setminus I)-1)=2^{a-d}\Delta,
\]
\[
J_{a'}=2^{a'-d}\Delta.
\]

For a'>=a, the shifted source relation is therefore

\[
2^{a'}+J_{a'}=2^{a'-a}(2^a+J_a).
\]

It has the largest possible common divisor, and its one-variable polynomials are proportional. Applying the distinct-prime-base moving-gcd argument here would violate the coprimality premise. It cannot prove that I eventually equals either full forest.

Splitting I by the two signed halves does not make its coefficient heights automatically small: the exposed root products and attachment multipliers may carry a positive fraction of the source height. The quarter-scale signed source corrections themselves have logarithmic height proportional to the source height. No small-height premise follows just from fixed X or from the disappearance of a charged label at infinity.

## 5. The new signed-edit rectangle theorem does not supply the missing bound

The complete new original `Reports/signed-edit-rectangle-20261207/PROOF.md`, immutable blob `f873b0b855dad11ba9142f9b9a2e4cf10f18975a`, was read.

Its rectangle alternative requires both a!=a' and e!=e'. In the fixed-e branch the second condition fails, so no new mixed solution is produced. Its small-label stability bound is still applicable, but depends on the total number

\[
q=|P\setminus P'|+|P'\setminus P|
\]

of genuine edits. At fixed e it gives, in its notation,

\[
2^{\min(a,a')}\le
2(5q)^{2^{q-1}-1}(p_{\min}+1)^{2^{q-1}}.
\]

Bounded X does not bound q because the edited rows may all have zero five-charge. Even combining the signed root witness p_min<=R(a)~2^{a/2} with this estimate does not yield a contradiction: for q>=2 the exponent 2^{q-1} is at least 2, and the right-hand side already has room for order 2^a or larger. That is an explicit algebraic reason the two existing bounds do not close the fixed-e branch.

The rectangle theorem is not defective; its additional bounded-edit or cross-exponent hypotheses are simply not consequences of the target premises.

## 6. Classical rational-abundancy finiteness was not silently generalized

Subbarao–Warren's classical finiteness theorems fix a=v2(N) or the total number of distinct prime factors. Graham's theorem treats squarefree odd part, which here is e=1. Fixing e>=41 and allowing arbitrarily many pure rows does not satisfy either classical hypothesis.

After bounded-X extraction, the equality

\[
F(D2)=\frac{5^X}{2^Y(1+2^{-a})}
\]

is a moving rational abundancy value approaching 5^X/2^Y. It is not an equality to one fixed rational for every finite forest. A proof excluding every rational limit of an unbounded complete prime forest with finite total five-charge would be a substantial additional theorem. It has not been proved by the previous one-ray irrationality, bounded-component compactness, or finite rational-prefix results. Several infinite rays or unboundedly many leaves are permitted, and no general rational-product irrationality assertion is valid merely from the irrationality of individual ray limits.

No applicable primary theorem establishing that missing rational-limit assertion was identified in this targeted attempt. The previous primary audits of Subbarao–Warren and Graham retain their stated scopes.

## 7. Outcome of the assigned bounded-X attempt

This attempt did **not** prove the fixed-e/bounded-X part of the assigned H2 statement. It also did not prove its unrestricted-X part. The exact signed gcd calculation sharpens what top-source coprimality does say, and the complete component example shows exactly why the proposed extension to internal migration is invalid.

The current obstruction is mathematical, not a missing bounded numerical search: arbitrary incomparable exact forests may exchange large pure subtrees and may have unbounded genuine edit count. The hypotheses needed to exclude that behavior have not been derived from E. No finite cap, no generic overlap, no prime-order bound, and no unproved finiteness theorem was inserted.

No remote changes or official proof submission were made by this reviewer.
