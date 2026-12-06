# Release review: zero-charge quotient rigidity

**Reviewer:** `/root/literature_audit`  
**Date:** 2026-12-07 JST  
**Reviewed file:** `research/Erdos1052/Reports/zero-charge-quotient-rigidity-20261207/PROOF.md`  
**Final reviewed version:** 26,013 bytes; SHA256 `3a2fa6d7c1211d3ecd44bc7475cb11b22dbd59afdc967885ada5f1e8fd83f840`.

## Verdict

**PASS on the mathematical statements and proofs, §§0–10.** No blocking mathematical error was found. The source-versus-quotient distinction, exceptional necessary shape, arbitrary-charge inequalities, and open limitations are preserved. The parent incorporated the minor definition correction, the empty-relative-quotient case, the explicit power-of-two hypothesis in §8.2, its dyadic normalization, and the historical qualification concerning the stronger odd-e H2 bound. All these final changes were read and checked.

This is an independent paper review, supplemented by the separate exact regressions in `independent_check.py` / `.json`. It is not a Lean kernel verification, a fresh exhaustive literature audit, or an independent rerun of every main-program count in the integrated report.

## 1. Definitions and factor additivity

The ordinary-admissibility valuation condition correctly produces a complete finite forest, including the possibility that its ordinary closure is empty. A factorization of an admissible odd integer gives disjoint complete factor forests; the largest-common-descendant proof covers the source/parent collision cases. Charges of 5 add even when several factors contain powers of 5. Thus (1)–(2) hold without a hidden squarefreeness assumption on 5.

**Resolved wording correction:** the final text states that ordinary prime factors in the source and in each row occur with exponent one, and explicitly permits arbitrary powers of 5. This correctly includes, for example, `T=25` with empty ordinary closure. The subsequent factor-additivity proof also handles this case correctly.

## 2. Pure normalization and the boundary arguments

The inherited uniform pure-forest bound applies to a standalone complete pure forest. Together with `2^(d-1)<Q<2^d`, it forces `H=d`; no whole-quotient abundance bound has been inserted as a new hypothesis.

The forced Mersenne leaf, the odd-baseline exclusion, and the first-parent argument are valid. In particular, at even `m>=6`, `x<=1/64`, so the displayed strict gap `x(1-43x)/24` is positive. Deleting the full path beginning at a selected leaf leaves complete side subtrees; no incomplete pruning is used in the bounds.

The m=1 separate proof was independently read in full and passed. Its four cases are exhaustive, all parity restrictions on unary exponents follow from unique supply of 3, and the bounds on the possible side leaves are justified. The m=2 Graham completion produces a unitary perfect number with squarefree odd part and is correctly labeled a classical consequence. The elementary m=2 proof in the independent note is a reproof, not a new classification claim.

The m=4 envelope is valid. Its two nontrivial leaf-path caps can also be verified by the short hand argument in the independent note, using the composite successors 247, 121, 973, 3895, 253, 1015, and 4063. Thus the boundary does not rely on extrapolating a finite root search.

## 3. Signed quotients in §4.3

The sign correspondence is correct: for odd multiplier residues `1,3,5,7 mod 8`, the numerator sign is respectively `epsilon,-epsilon,-epsilon,epsilon`. It follows directly from `U^2=-1`, `U+1=-epsilon V`, and the numerator expression `U^t+eta V U^((t-1)/2)+1`.

The ratio uses the **denominator sign** as its subscript. For denominator minus, either `f_-(y)>f_-(x)` or `f_+(y)>1>f_-(x)`, so `R_->1`. For denominator plus, `y<=1/8` and `x<=1/2` give

\[
R_+\ge\frac{7/8}{13/8}=\frac7{13}>\frac12.
\]

Multiplication by each forest factor, which is at least one, preserves these lower bounds. Since both normalized cancellation products are integral powers of two, they are at least 2 and 1, respectively. Their product is exactly one by the total-height normalization. This contradiction does not require individual quotient factors to have the same numerator sign as their denominators.

## 4. Packet classification and exceptional table

The factorization (8) holds for `m=bu`, `b=2^k`, with odd `u`; it does not require primitive prime factors or denominator-source admissibility. Every new packet inherits local admissibility and purity from the quotient.

A positive-radical packet has normalized factor greater than one. Its pure cancellation therefore has dyadic value at least two, yielding the abundance contradiction in §6. If one prime's multiplicity increases and a distinct prime is present in the final support, the proposed new two-prime-radical divisor is indeed a divisor of the final odd index and not of the initial odd index. This forces the single-prime axis.

The tripling exclusion first proves there is only one leaf, so invoking the previous pure-path theorem is legitimate. The alternating-layer argument then excludes two consecutive new layers.

All entries in the exceptional table are necessary conditions. The extra `q=1 mod3` in the even-k, `q!=5` row is correct: `j` is odd and `2^k=1 mod3`, so `q=2 mod3` would force a composite leaf exponent. No existence or sufficiency claim is made. The inequality `mt<=m^2/4` is stated only for the exceptional shape, and the surviving m=1 and m=2 cases are kept separate.

## 5. General charge and full-source corollaries

Increment factorization and exact charge additivity justify (14). Two adjacent zero-charge increments would combine into a pure admissible quotient with composite multiplier, contradicting the all-baseline classification. The ordered refinements are valid: the proof chooses a prime ordering when required and does not claim that every ordering has all positive increments.

For a full source with `a=2u`, the baseline 5 has empty ordinary closure and charge one, so the relative charge is exactly `X-1`, including when `5|u`. For a dyadic baseline at least 4, the `b=4` source is inadmissible and `b>=8` cannot have zero charge by the uniform pure gap. Hence `X_b>=1` wherever the baseline is admissible. The relative charge is `X-X_b`, and (15)–(18) follow. Empty relative quotients at `u=1` do not invalidate these formulas.

The report correctly does not deduce an upper bound on a large prime multiplier from a bound on `Omega`. The final §8.1 explicitly retains the earlier odd-e H2 bound `Omega(u)<=X-4`, and explains that (15)–(16) are not numerical improvements in that subcase. Their broader local hypotheses are distinguished from that earlier stronger conclusion.

## 6. Detailed check of §8.2 for arbitrary whole-quotient charge

This localization is valid without `F(whole quotient)<2`.

For an even-radical packet, assume for contradiction that its own charge is zero. Its own complete pure forest satisfies `F<=C_*`. In (10), its exponent `z>=b>=8`, so `x<=1/256`. Thus

\[
F\ge\frac{2}{1+x}\ge\frac{512}{257}>C_*.
\]

For a squarefree odd-radical packet, its `c=d/rad(d)` equals one, so `x=2^{-b}`. Write `R=Q_d/2^D`. By (11), `1-x<R<1`; the pure-forest bound gives

\[
\frac12<R F<2.
\]

But `R F=2^{H-D}` is an integral power of two. It must equal one, and hence `F=1/R`.

The strict lower bound `R>1-x` then forces every leaf exponent to exceed b. If the leaf exponent b+1 is absent, the path envelope gives `F<=1/(1-x/3)`, whereas (11) gives `F>1/(1-x+2x^2)`. The latter is larger, since `x<1/3`. If the first parent is absent or not the doubling parent, the envelope instead has denominator `(1-5x/8)(1-x/3)`. The difference from `1-x+2x^2` is the displayed positive `x(1-43x)/24`. Thus the same leaf and parent are forced, and the power-of-two congruences exclude the packet.

Every selected packet therefore has integer charge at least one. The selected divisor family is defined by an intrinsic property of each divisor—an even number of distinct prime factors, or a squarefree odd number—and is nested under divisibility of indices. The formula for `C(u)` counts precisely that family, including `C(1)=1`. Summing the new selected packet charges proves (19).

**Clarifications incorporated and checked:** §8.2 now explicitly repeats `b=2^k>=8`, `u` odd and positive, and `t>1` odd, with only quotient admissibility assumed. It also includes the `1/2<R F<2` normalization. The power-of-two condition needed for the congruence exclusion and the absence of a whole-quotient abundance assumption are therefore both explicit.

## 7. Scope and release decision

The all-m zero-charge theorem, the local multiplicity bounds, and the packet-potential localization survive independent scrutiny. The stronger old results are identified as inherited; no general H2 finiteness, absolute exponent bound, or sufficiency of the remaining exceptional shape is asserted.

**Final release mathematical gate: PASS.** All requested editorial clarifications have been incorporated in the version identified above. No further mathematical patch or additional large finite search is required by this review. The main audit's finite counts are not substituted for the universally quantified proofs.

**Signed:** `/root/literature_audit`, independent reviewer, 2026-12-07 JST.
