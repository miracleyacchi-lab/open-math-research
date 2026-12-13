# The even axes and the two remaining sources of square witnesses

[Official parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean), definition blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc. For $3\le a\le m$, $m<(a-1)(m-1)$, outside $(3,2p+1,2p+1)$ and $a=5,6,7$, take $r=\lceil am^2/(a+2m-2)\rceil$. The required grid has $2am^2+1$ elements. The three factor arrays must be chosen before the complex tensor to be represented. In the checked code this conclusion for one format is `SquareWidthAnchors.BoundedSquare a m`.

## Unconditional result

[Even.lean](Even.lean) proves `EvenClosure.from24`. For **every even** $a\ge24$ and **every** $m\ge a$ it supplies the grid above, without any hypothesis about a list of exceptional formats, minor ranks or odd-axis geometry.

1. When $m\ge2a$ the far allocation applies already for $a\ge21$. For $a\ge32$, divide the remaining range at $4m=5a$. The two near allocations cover it, including the boundary. In each case substitute $a=2s$ in the checked even allocation. The even proof is independent of the restricted triple construction.
2. In the finite range, an anchor has $m<a+2$ or $r(a,m)<r(a,m-2)+a$. The width induction in the existing proof needs precisely these exceptional increments, separately for each parity. Its coarse bound $m\le a+a(a-2)^2+1$ and the existing coverage tables give a position among 642 entries whenever the uniform estimates do not apply. The proof of `locate` uses the case-specific coverage lemmas directly, so no geometric hypothesis is used to retrieve the index.
3. Alignment with the 495 compact codes identifies the actual format. The even numerical test then gives its witness. All 40 middle entries are handled by the middle formula. Thus the 232 even codes and 40 middle cases require no external certificates. Lean proves every one of the final 107 first coordinates is less than 24. This eliminates the entire final list at once under the stated bound. Applying `UniversalSquareGrowth.width_step` completes the induction.
4. For even $8\le a<24$ the same proof, `even_all`, only asks for the entries with that value of $a$. Across these axes there are 47 such entries. The far region still applies at $a=22$ for $m\ge44$. The bound 24 is a sufficient threshold.

## Connection to the full statement

[Unified.lean](Unified.lean) proves `DiagonalStack.exact_of_geometry` using two explicit hypotheses. One is `DiagonalStack.Entries` from [the 107-case argument](../diagonal-stack/PROOF.md). The other is `RestrictedHead.RestrictedOvermark` for the odd construction. This uses the [original assembly](../exact-assembly/PROOF.md), in particular all three unbounded regions. The even result alone does not supply the second hypothesis.

[Close.lean](Close.lean) is the next interface. Its second argument is the conjunction of twelve unit statements for integer minors mapped to the complex numbers. [tiles.py](tiles.py) keeps the original seven ordinary matrices, derives pivot traces over the field of order 1009 and separates the corresponding proof terms. The checker in the proof verifies each pivot and its inverse. The generation algorithm does not appear as an axiom. The two satellite source corrections normalize the product of dimensions and transport a bound by equality. They also remove a tactic after a goal had closed.

[verify12.py](verify12.py) reconstructs all twelve matrices from the staged Lean data, checks the support restrictions, selection, activation and every pivot, and tests the coverage of the pivot columns. The output was `ALL_OK 12 pivots 1968 prefixes 82`. This is a separate numerical check. The Lean statements `UnitObligations` and `Entries` must still be discharged by proof terms to claim a solution. The staging script also emits experimental unit files and their final combination. Their presence does not certify that they compile.

## Reproduction

From the repository root in the pinned Lean 4.33.1 environment, choose a fresh output directory. Use the compiled Mathlib dependencies of the project.

```bash
set -eu
p=Friedland/Workstreams/SQUARE-H2/2026-12-13
out=$(mktemp -d)/square
python3 -B "$p/even-and-geometry/build.py" "$out"
python3 -B "$p/diagonal-stack/verify107.py"
python3 -B "$p/diagonal-stack/slices.py"
cp "$p/even-and-geometry/verify12.py" "$out/"
(cd "$out" && python3 -B verify12.py)
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in SquareNew SC Pairs Ranks Triples Sched Diagonal StackEnd Even Unified SqAudit; do
  lean -j1 -DautoImplicit=false -DwarningAsError=true --root="$out" -o "$out/$m.olean" "$out/$m.lean"
  leanchecker "$m"
done
```

For the satellite extension the order is Sat, SReplay, TBase, Tile0 through Tile6, Cards, Close, Verified, Sparse. The separate Unit files import Sparse. The arithmetic scripts use NumPy and Python assertions. The build stages the original materials in a temporary directory and leaves the earlier verification tree intact.

## Checked status

The first chain through Unified and SqAudit passed strict Lean. The axiom audit of `from24`, `joint`, `bounded` and `exact_of_geometry` lists only propext, Classical.choice and Quot.sound. This establishes the displayed types with precisely their stated hypotheses. A successful audit of a conditional theorem does not supply its hypotheses. The combined square sources exceed the ordinary single-file allowance. No submission or acceptance is claimed.

## Additional checks on the staged factors

The ten proof modules SquareNew, SC, Pairs, Ranks, Triples, Sched, Diagonal, StackEnd, Even and Unified each passed leanchecker in addition to strict elaboration. The independent replay uses the previously compiled imported modules for each check.

[independent.py](independent.py) constructs the seven ordinary matrices and twelve selected jet matrices directly from the factor arrays using Kronecker products. It uses the selected original columns in their recorded order and eliminates with the last available pivot row, without using any of the old pivot traces. Modulo 65537 the determinants were respectively 65533, 65513, 64961, 13824, 35410, 42312, 29025 and 6623, 38335, 1497, 15599, 60315, 27051, 46608, 4605, 25116, 55846, 61361, 46918. Thus these particular integer determinants are nonzero. This second computation is external to Lean.

For the smaller Lean import closure use [low_imports.py](low_imports.py) in the generated directory. It extracts the same definitions from Triples, Cards, SReplay and Sparse. Compile arithmetic/FastData.lean and then the separate Fast files in that directory, with the latter on LEAN_PATH. These are isolated Boolean certificates with their own namespace environment. They do not automatically become unit proofs in the geometry build. [residual_units.py](residual_units.py) takes the indices of actually compiled Unit files in the latter build and writes the explicit partially discharged theorem. An incorrect index cannot supply the unit proof because the generated source imports the named file and references its theorem.

Strict extension modules completed here: Sat, SReplay, TBase, Tile0, Tile1, Tile2, Tile3, Tile4, Tile5, Tile6, Cards, Close, Verified, Sparse, Unit0, Unit4, Unit1, Unit8, Rest, RestCheck. Standalone arithmetic modules completed: FastData, Fast0, Fast4, Fast1, Fast8. No full H2 conclusion is asserted.

## Final checked implication

[Rest.lean](Rest.lean) imports SeedData and the geometry-level Unit modules for indices 0, 1, 4, 8. [RestCheck.lean](RestCheck.lean) checks its type and axioms. The theorem `DiagonalStack.exact_of_certificates` now asks for `Frozen.Remaining` and the minors with indices 2, 3, 5, 6, 7, 9, 10, 11. To reproduce this implication, include SeedData and SeedCheck after Unified, then the satellite extension, then the imported Unit modules, Rest and RestCheck. The proof of each support constraint now unfolds both Respects and markAllowed, as in the original satellite proofs. The last branch of each finite dispatch contradicts the strict bound 3 < 3 by irreflexivity.

The next 108 by 108 unit did not complete within the local memory budget. The external computations are kept separate from the checked Lean statements.

After individual leanchecker runs of the first ten modules and Sat, a separate application of Lean.Environment.replay loaded Unified and Sat once and replayed the following modules in order. SeedData, SReplay, TBase, Tile0, Tile1, Tile2, Tile3, Tile4, Tile5, Tile6, Cards, Close, Sparse, Unit0, Unit4, Unit1, Unit8, Rest. This additional check used the kernel replay API. It is separate from the upstream submission checker.
