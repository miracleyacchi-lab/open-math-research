# Fixed-transfer finite-state grammar attempt

2026-12-07 JST. Independent attempt for the exact assigned Erdős #1052 H2.

## Outcome

I did not obtain a finite-state description of all actual fixed-X prime forests, and did not prove fixed-X finiteness. The proposed route was examined at the level of exact integer carries, formal forest polynomials, and the prime-reuse pumping step.

The main diagnostic is explicit: **bounded total five-degree, even together with the full binary source identity and distinct integer-label supply, does not bound the exact binary carries**. A simple degree-one relaxed family below has unbounded carries. This is not a genuine-prime family or an H2 counterexample. Its role is to locate the missing arithmetic ingredient precisely: any successful state compression must use prime-factor uniqueness or primality in a way that excludes the family, rather than derive finite memory from the bounded five-degree alone.

This is an unsuccessful universal-proof attempt and an applicability audit, not another conditional complexity theorem and not a claim of a completed part of H2.

## 1. Prior work actually reviewed

Complete local texts read:

- `Reports/nested-power-grammar-20261206/PROOF.md`.
- `Reports/reverse-charge-coefficient-20261206/PROOF.md`.
- `Reports/analytic-component-limits-20261206/PROOF.md`.
- `Reports/joint-carry-width-20261205/PROOF.md`.
- `Reports/exact-integer-padding-20261205/PROOF.md`.
- `Reports/high-precision-carry-barrier-20261205/PROOF.md`.
- `Reports/h2-defect-embedding-20261207/deep_fixed_e_attempt.md` and `deep_fixed_e_return_attempt.md`.
- `Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md`.
- Later primary-literature audit `Reports/source-path-dyadic-valuation-20261206/LITERATURE_AUDIT.md`, including its Hargrave v2 and DeBoer corrections.

The previous nested grammar theorem explicitly assumes bounded syntax cost. The reverse-charge theorem bounds weighted coefficient tails but not all coefficient magnitudes by a constant. The analytic-limit note already gives a degree-one, two-ray relaxed rational-value example. The exact-padding note already gives a full relaxed fixed-e=44, X=29 family. The simpler family below is a transparent check of the carry mechanism, not a new claimed advance toward H2.

## 2. The exact grammar and the quantity that is bounded

For an actual complete binary source forest, write

\[
p_v+1=2^{h_v}5^{w_v}\prod_{u\in C(v)}p_u,
\quad h_v\ge1,\quad w_v\ge0.
\]

Ordinary labels are distinct primes outside 2 and 5 and each ordinary prime is supplied exactly once. Define the bivariate root polynomials

\[
P_v(Z,U)=U^{w_v}Z^{h_v}\prod_{u\in C(v)}P_u(Z,U)-1,
\quad P=\prod_{\text{roots }v}P_v.
\]

Then

\[
P_v(2,5)=p_v,\quad \deg_Z P=H:=\sum h_v,
\quad \deg_U P=W:=\sum w_v.
\]

If `c=v5(2^a+1)`, `X=c+W`, and `Y=a-H`, the full source equality is

\[
5^c P(2,5)=2^a+1,
\quad a=H+Y,
\quad 2^Y<5^X<2^{Y+1}.
\]

Thus fixed X bounds the U-degree and fixes Y. It bounds the number of vertices with positive w. It does **not by counting alone** bound the number of operations at U-degree zero. Proving that actual full source solutions nevertheless admit such a bound would be substantive new mathematics; no genuine counterexample to such a possible theorem is asserted here.

In reverse form the established antichain series has degree at most X in U (or in the corresponding reciprocal variable). Its coefficients are power series in the binary variable, not a fixed finite list of scalar states. Bounded degree in one variable does not convert those coefficient series into rational functions or finite automata.

## 3. Exact binary carry recurrence, including the bounded final state

Set `A(Z)=5^c P(Z,5)`, of degree H, and

\[
R(Z)=A(Z)-Z^a-1=\sum_{i=0}^{a}r_i Z^i.
\]

Since R(2)=0, define

\[
t_{-1}=0,\qquad
t_j=2^{-j-1}\sum_{i=0}^{j}r_i2^i\in\mathbb Z.
\]

Integrality follows because the omitted upper terms are divisible by `2^(j+1)`. The recurrence is

\[
\boxed{2t_j=t_{j-1}+r_j.}
\]

The final state is `t_a=0`. Since `a=H+Y` and Y>=1,

\[
\boxed{t_H=2^{Y-1}},\qquad
t_{H+s}=2^{Y-1-s}\quad(0\le s\le Y-1).
\]

This is a useful exact boundary condition: fixed X does bound the last nontrivial carry. It does not show that all earlier carries lie in a fixed finite interval. Their recurrence uses the unrestricted intermediate coefficients r_j.

Congruence classes of the carries modulo a fixed integer do form a finite set. Repetition of such a residue state does not identify the integer carry, the multiplier, the side subtrees, or the rest of the source equation. Pumping after retaining only residues would require a separate preservation proof.

## 4. Full-source, five-degree-one relaxed family with unbounded carries

All claims in this section concern **odd integer labels**, not ordinary prime labels. They show why an algebraic proof that ignores prime-factor uniqueness cannot finish the finite-state step.

### 4.1 A small exact seed

Take e=1 and a=4. The five source is

\[
5+1=2\cdot3,\qquad3+1=2^2.
\]

Use the binary integer-label chain

\[
9+1=2\cdot5,\qquad17+1=2\cdot9,
\qquad2^4+1=17.
\]

Its binary polynomial is

\[
P_0(Z,U)=UZ^2-Z-1,
\quad P_0(2,5)=17,
\quad P_0(1,5)=3.
\]

It has H=2, W=X=1, Y=2, and c=0. All labels 3,9,17 are distinct odd integers coprime to 5 and every integer label has exactly one supplier. The integer-label product identity is exact:

\[
(2^4+1)(5+1)(3+1)(9+1)(17+1)
=2^5\cdot5\cdot3\cdot9\cdot17.
\]

The actual prime requirements fail immediately: 9 is composite, and its prime 3 is already used by the five source. Thus this is not the unitary-perfect equation of the integer obtained by multiplying these labels.

### 4.2 Arbitrarily many exact extensions at the same X

If n is divisible by 4, put

\[
Q_n(Z)=Z^{2n}-\sum_{j=0}^{n-1}Z^j.
\]

It is the exact polynomial of the pure integer-label chain

\[
q_j=1+2^j(2^n-1),\qquad1\le j\le n,
\]

because

\[
q_1+1=2^{n+1},\qquad q_j+1=2q_{j-1}\ (j\ge2).
\]

Its total binary charge is 2n, its five-charge is zero, and

\[
Q_n(2)=2^{2n}-2^n+1
=\frac{2^{3n}+1}{2^n+1}.
\]

All these labels are 1 modulo 5 when 4 divides n. The smallest is `2^(n+1)-1`, larger than every existing label in the construction; hence new and old labels are distinct. Define

\[
n_j=4\cdot3^j,\qquad
P_{j+1}(Z,U)=P_j(Z,U)Q_{n_j}(Z).
\]

Inductively,

\[
P_j(2,5)=2^{n_j}+1,
\quad\deg_Z P_j=n_j-2,
\quad\deg_U P_j=1.
\]

The five source remains {3}, e=1, X=1 and Y=2 throughout. Therefore the entire relaxed two-source identity and all integer-label rows remain exact. At the first extension the new labels are 31,61,121,241; 121 is another explicit failure of primality.

### 4.3 The exact carries are unbounded

More generally let A(Z) be any integer polynomial with degree at most n-1 and `A(2)=2^n+1`. For

\[
R_{\rm new}(Z)=A(Z)Q_n(Z)-Z^{3n}-1,
\]

the carry at index n-1 is

\[
\boxed{t_{n-1}=1-A(1).}
\]

Indeed, the `Z^(2n)A` and `Z^(3n)` terms do not contribute below n. If `A=\sum A_iZ^i`,

\[
\begin{aligned}
\sum_{k=0}^{n-1}[Z^k]R_{\rm new}\,2^k
&=-1-\sum_i A_i(2^n-2^i)\\
&=-1-2^n A(1)+A(2)\\
&=2^n(1-A(1)).
\end{aligned}
\]

For the family above,

\[
P_j(1,5)=3\prod_{i=0}^{j-1}(1-n_i).
\]

Its absolute value grows without bound, while X=1, Y=2 and the U-degree all remain fixed. The successive new-forest carries at the indicated index are -2,10,-98,3466,... . Thus **even the full relaxed source identity and a fixed final carry do not bound the intermediate integer carries**.

This improves transparency of the already-known relaxed-padding obstruction; it is not a counterexample involving genuine prime forests, no original H2 hypothesis is declared false, and it is not claimed as progress on the missing uniform bound.

## 5. Where prime-reuse pumping would become valid

Along a fixed upward path, a completed context acts on its entering label by

\[
p\longmapsto A p-B,
\]

where A includes powers of 2 and 5 and the labels of all off-path child roots. Suppose a fixed context is iterated **consecutively on an infinite tail**, or a fixed finite block of contexts repeats periodically. Sampling at consecutive block boundaries then gives

\[
p_{j+1}=A p_j-B\qquad\text{for every }j\ge0
\]

with fixed integers A,B, strictly increasing prime labels, and `gcd(A,p_0)=1`. The affine map is a permutation modulo p_0, so its orbit from zero returns to zero. A later label is divisible by p_0 and larger than it, a contradiction. A finite pumping argument likewise needs a valid run containing sufficiently many **consecutive** iterates of this fixed map. Infinitely many occurrences separated by uncontrolled contexts do not suffice. This is the established modular-return mechanism.

The missing implication is **fixed X => an eventually periodic exact context tail, or a valid pumping construction producing arbitrarily many consecutive iterates**, or an equally strong arithmetic replacement. Bounded five-degree only controls the powers of 5 in A; powers of 2, off-path products, and the additive constant B may vary. Consecutive contexts congruent to one fixed invertible affine map modulo the entering prime can suffice for modular return if that congruence and a valid continuing run are proved. Mere repetition of a compressed residue-state supplies neither. Repeated tree shape is also insufficient when its multipliers or attached subtrees vary.

A finite grammar whose membership genuinely preserved the full source equations, all prime labels and global prime uniqueness would permit a strong pumping argument. But proving that the class is recognized by such a finite grammar is the hard step, not a consequence of having only two distinguished primes. Treating the ordinary prime labels as part of the state gives an unbounded alphabet; omitting them requires proving exactly how their divisibility constraints survive pumping.

## 6. Why neither the known norm bound nor rationality closes the state gap

The previously established reverse-charge bound controls coefficient tails at every radius below one. In particular it gives subexponential growth estimates as the binary degree increases. Subexponential growth is not a uniform finite bound on integer carries. The degree-one family in Section 4 demonstrates this distinction within the full relaxed source grammar.

Likewise the actual fixed-X limit gives a rational value `L(1/2,1/5)=2^Y/5^X`. It does not give a rational function L. The archived analytic-component-limit example already has bounded five-degree, the recursive antichain structure, and a rational value at that point while its generating function is transcendental. Its labels fail primality, precisely the arithmetic condition that a new proof must exploit.

For a single prime ray, a rational normalized limit produces *bounded integer remainders*, which in turn give finite-state reverse uniqueness and periodic multipliers. For an arbitrary forest, the exact update subtracts a variable product of competing frontier roots. No bound for that product or the associated integer remainder was obtained from fixed X. Replacing it by an assumed bounded defect would return to the already-proved conditional termination theorem rather than settle the requested general case.

## 7. Final assessment

The finite-state/pumping route remains possible only if a new theorem makes **genuine prime-factor uniqueness** control the changing frontier or the exact source carries. The work above supplies no such theorem. It rules out a specific shortcut—deriving bounded integer memory from bounded five-degree and the source equation alone—and preserves the valid role of primality in the pumping step.

No unrestricted fixed-e or fixed-X finiteness, uniform bound on a, or proof of the original Erdős problem was obtained. No Lean proof or external formal acceptance is claimed.

## 8. Exact diagnostic check

`grammar_carry_check.py` reconstructs every integer-label row and binary polynomial from the small seed through exponents 4,12,36,108,324,972. It checks both source products, all local rows, distinctness and single **integer-label** supply, total charges, the full relaxed product identity, independently accumulated polynomial carries, the bounded final states `[2,1,0]`, and the formula `t_(n-1)=1-P_j(1)`.

The actual run succeeded and is recorded in `grammar_carry_check.json`. The marked carries were -2,10,-98,3466,-370754; the maximum absolute carry at the last checked endpoint was 379787. These checks do not prove the infinite family by extrapolation: Sections 4.2–4.3 supply the induction and exact algebra. They are arithmetic regressions only, with zero genuine H2 solution controls. The checker explicitly records `9=3^2` sharing prime 3 with the five source and the additional composite `121=11^2`.
