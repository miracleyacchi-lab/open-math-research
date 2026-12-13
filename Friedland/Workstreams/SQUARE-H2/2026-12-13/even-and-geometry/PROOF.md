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
