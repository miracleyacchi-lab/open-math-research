# Third gap: reusing the exact matching proof with fewer owners

For this note `c=a+b+1`, `L=a+b-2`, `R=expected a b c`,
`E=ab-R`, and `σ=R(L+c)-abc`. In the thin branch the canonical
index `s` has `R<c*s`; the uniform matching theorem cannot be
applied with `s`. It does **not** require the uniform size to be
canonical. Put `u=R/c` and `v=R%c`. Then `c*u≤R`, and
`u<s` implies the checked size restriction `2*u≤a`. The exact
identity
[
  σ+Ec=RL=(cu+v)L
]
shows `E≤uL` iff `vL≤σ`. In the latter case
`third_gap_canonical_matching_grid104` gives genuine original
GridSpan at the original critical rank. In particular this works
when `c∣R` (independent of the previously excluded `a∣R`).
Conversely, when `σ<vL`, no `u'≤u` meets the matching budget,
and a larger `u'` violates the slot condition. This is a limit
of this **specific** sufficient method, not a counterexample to H3.

## Reuse boundaries

| Available route | Exact hypothesis | Applicability to ThirdThin107 |
|---|---|---|
| `third_gap_actual_canonical_nonnegative104` | canonical lower inequality, `E≤sL`, and `c*s≤R` | Last condition is false here. |
| `third_gap_canonical_matching_grid104` | `4≤a≤b`, `2*u≤a`, `c*u≤R`, `E≤uL` | New adapter derives all conditions from `vL≤σ`. |
| `third_gap_independent_slice_grid104` | `u≤a`, slots, and `E≤u(L-u+1)` | Does not help beyond matching when `u≥1`; budget is stronger. |
| Equal/full or low canonical routes through five | canonical `s≤5`, or separately checked exceptional data | Not inherited for `s≥6`. |
| Analytic sparse cyclic two-class grid | `25≤a, 6*a≤b,696≤b`, direct-four exclusion | Already excluded from ThirdThinLeft109. |
| Paper G31 | true canonical layer, positive budget and strict format | Covers the paper branch, but not by the two-class or uniform matching Lean theorems. |

Paper reference `Friedland/Workstreams/RECT-H3/2026-12-15/low-positive-affine-classes/PROOF.md`
at `53cb39adbdab13938d59043c48fdb7ce2bc1578b`: section 1 invokes G9
if `d=0`, and WIDE_EVEN/WIDE_ODD if `a≥3*s`; for the remaining
`2*s+1≤a<3*s`, G29/G30/G31 use genuinely nonuniform owner rosters
and simultaneous star routing (sections 2 and 3, with all bounded
residues in section 4). These steps, including actual pair/ordinary
label independence and the lift to one common tangent chart, are
not discharged by the existing Lean balanced matching theorem.
This audit does not assert a new proof of all of G31.

## Verification

`src/ThirdThinRemainder109.lean` passed strict Lean and `leanchecker`
against the pinned ThirdDisjoint107 import graph, using Lean 4.33.1 and
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. No existing dependency
was rebuilt. Build 4.115s / peak RSS 3,220,548 KiB; per-module replay
11.302s / 2,833,016 KiB. Axioms exactly `propext`, `Classical.choice`,
`Quot.sound`. This is neither a full clean kernel replay nor submission.

Run with the verified Wave107 imports on `LEAN_PATH`:
```bash
mkdir -p obj
export LEAN_PATH="$PWD/obj:$LEAN_PATH"
lean -j1 -M3350 -DwarningAsError=true --root=src -o obj/ThirdThinRemainder109.olean src/ThirdThinRemainder109.lean
leanchecker -v ThirdThinRemainder109
```
