# Closing the 12 direct jet minors and both parities of the large axes

[Official parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean) · [Previous assembly](../even-and-geometry/PROOF.md) · [Remaining finite inputs](../diagonal-stack/PROOF.md)

## Exact results

Theorems in [NewUnits.lean](NewUnits.lean) together give all 12 unit statements in RestrictedProviderBridge.UnitObligations and the unconditional RestrictedOvermark. The proof reuses the seven ordinary certificates, the four earlier jet proofs, and the existing support, prefix and deformation arguments. The new elimination proofs are for jet indices 2, 3, 5, 6, 7, 9, 10 and 11. They use the original integer factors and selected columns of directMinor.

The unconditional result in [Axes.lean](Axes.lean) covers every $m\ge a\ge24$, including odd first axes. It also covers $a\ge21$ and $m\ge 2a$. The stronger statement in [Finite.lean](Finite.lean) covers all $m\ge a\ge14$ except the 38 displayed pairs in exceptions. In particular every $m\ge40$ with $14\le a\le m$ is covered. The conclusion BoundedSquare uses $\lceil am^2/(a+2m-2)\rceil$ points in the prescribed integer grid, with the points chosen before the arbitrary complex tensor.

For the finite range, first applies the checked codes to 495 scheduled cases and the previous proof to 40 middle cases. All literal seeds in the target range lie in exceptions. An implication checked in Lean for each of these 38 pairs says that if the expected rank at width $m+2$ is the expected rank at $m$ plus $a$, the successor also belongs to exceptions. Taking the contrapositive permits width induction for every pair outside the list. No enumeration of unbounded widths is used.

## Exact integer arithmetic

[Digits.lean](Digits.lean) proves the carry bounds for base $2^{39}$. The modulus is $8191=2^{13}-1$. Split each digit into three 13-bit parts and add them simultaneously. [Fold.lean](Fold.lean) proves that the new digit is less than 24576 and unchanged modulo 8191. A combination with at most 512 coefficients below 8192, together with its source row, has no carry. Divisibility of masked digits is verified by exact integer multiplication by 8191. Correctness never relies on a guessed quotient.

[Engine.lean](Engine.lean) reads a sequence of pivot rows, pivot coordinates, term counts and packed row combinations. [Elim.lean](Elim.lean) proves that each step preserves an annihilating row equation. A fresh pivot is nonzero and vanishes at every previously marked column. Reverse induction then shows that all coordinates of an annihilator vanish. The final mask must cover every coordinate.

[Tensor.lean](Tensor.lean) proves that multiplication of three appropriately spaced words produces the tensor product in the order of finProdFinEquiv. [Bridge.lean](Bridge.lean) handles all arms, the central unit columns and the additional columns. Reusing packed factors is proved extensionally equal to the original formula. The matrix in the elimination is the transpose of the chosen integer minor. The determinant is nonzero modulo 8191, hence nonzero over the integers and over the complex numbers.

## Reproduction

Start with the directory built through Rest in [the previous instructions](../even-and-geometry/PROOF.md), including SeedData. From inside it, run plans.py by absolute path to generate PackA.lean, PackB.lean and PackC.lean from Cards.lean. Copy the remaining Lean files from this directory. With the build directory first on LEAN_PATH and Mathlib pinned as in the parent project, run

```bash
set -eu
for n in Digits Engine Fold Elim Tensor Bridge PackA PackB PackC NewUnits Axes Finite WordAudit; do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$n.olean" "$n.lean"
done
```

The generator uses NumPy to search for hints. The three generated sources were independently regenerated and compared byte for byte. All three passed decide +kernel on the actual matrix definitions. The full additional chain of 12 proof modules passed Lean.Environment.replay after importing Rest. The 22 checks in WordAudit only use propext, Classical.choice and Quot.sound. The old large numerical job for minor 5 is unnecessary.

The full square H2 still requires the literal inputs in exact_of_107. This modular development exceeds the normal single-source submission limit and has no official solution declaration.
