# Third gap: mask-free transport with a class-two reserve

**Scope.** The conclusion of `grid_of_third_scalar107` is
`GridSpan a b (a+b+1) r`. Its inputs are *only integer inequalities and
equalities*; there are no incidence, genericity, rank, donor, or mask
premises. An application at the critical rank must also identify `r` with
`expected a b (a+b+1)`. The theorem is a sufficient criterion, not by
itself a claim of coverage of any finite list or of the full H3 target.

## Proof and exact dependencies

1. **Owners** (`ThirdOwnerGroups107`). Let `m=⌊r/a⌋=⌈b/2⌉`. Use the
   already checked `balancedOwner100` word of length `a`, total `r`.
   The cyclic two-term floor increment, including the wrap-around pair,
   lies between `b+1` and `b+2` because
   `2r = a(b+1)+n₂` and `n₂ < a`. The excess over `b` classifies
   each sender. Sum the pair sizes to get exactly `n₂` class-two owners
   and `n₁=a−n₂` class-one owners. With even `b`, every class-two
   owner has size `m+1`; with odd `b`, every class-one owner has size
   `m`. Thus one mass is known by multiplication and the other by
   subtraction from `r`. The Lean proof uses actual equivalences of index
   types, so counting does not lose labels or multiplicities.
2. **Demand** (`ThirdScaledDemand107`). For receiver `g`, let `M` be
   the owner word, `p=M(g)+M(prev g)`, `e=a+b+1−p`, `K=b−M(g)`,
   `X=Ke−(r−p)` in the integers. The two possible `p` give
   `(b−m−1)(a−1)+b+2 ≤ X+r ≤ (b−m)a+b+1`.
   The lower-end check ensures nonnegativity *before* conversion to
   naturals. Pad by the same balanced floor increment of
   `σ=r(2a+2b−1)−ab(a+b+1)`, obtaining `Z`. That increment, multiplied
   by `a`, differs from `σ` by at most `a−1`. The scalar tests thus
   certify `zlo+2ka ≤ aZ ≤ zhi+2ka`. The tested slot inequality implies
   `2Z+5e ≤ Ke`. Consequently any `Q₁+2Q₂=Z` fits the original
   `2⌈Q₁/e⌉+3⌈Q₂/e⌉ ≤ K` receiver budget.
3. **Reserve and rounding** (`ThirdReserve107`). Use *one common* integer
   reserve `0≤k≤10`. No recipient-specific choice is supplied. The exact
   identity `∑Z=N₁+2N₂` follows from `third_padded_group_balance100` on
   the original cyclic roster. Put `W=Z−2k` pointwise,
   `V=N₂−ka`, `T=N₁+2V>0`; then `∑W=T`. All subtractions are checked.
   The original `proportional_two_class_rounding103` (in turn using
   `exact_proportional_round103`) rounds the two classes at totals
   `N₁,V` and demand `W`. Its hypotheses follow from `7T≤N₁W`.
   Its strict errors give `6≤Q₁≤U₁` and `10≤Q₂≤U₂` after adding back
   `k` to each second-class output. In particular, the lower condition
   becomes `(10−k)T≤VW`. A positive reserve can therefore succeed even
   when the unshifted proportional floor falls below ten. This changes
   the rounding, not the class balances or demand. At `k=0` it reduces
   to unshifted proportional rounding.
4. **Actual geometry** (`ThirdRobustGrid107`). The integer sender-size,
   receiver-size, two Hall inequalities per class, slot, and signed
   demand tests are now discharged for this single global plan. Apply
   `grid_of_pure_numeric_transport102`, including the previous/next
   cyclic orientation conversion. It constructs the physical packet
   plan and actual tangent witnesses. The conclusion is the bounded
   grid with the three factors fixed before the universal tensor,
   not an abstract rank upper bound.

## Verification

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
`DEPS.tsv` records topologically sorted project modules, their SHA-256
source and observed object hashes, Git blobs, paths, and direct imports.
The 142 reused source blobs were matched against the tree of
`53cb39adbdab13938d59043c48fdb7ce2bc1578b`; four local paths relative
to this directory are the new modules. `EXTERNAL.txt` lists direct
external imports. The object hashes identify this run, not a cross-build
reproducibility guarantee. The dependency inventory checks module imports;
it is not a proof of declaration-level minimality or a replacement for the
full official submission replay.

With the indicated verified upstream objects and matching Mathlib on
`LEAN_PATH`, use the following commands in this directory. For an isolated
clean build, first materialize the 142 pinned files in manifest order into
a flat upstream source directory and build each with that directory as its
module root, using its already-built predecessors.

```bash
set -eu
mkdir -p obj
export LEAN_PATH="$PWD/obj:$LEAN_PATH"
for m in ThirdReserve107 ThirdOwnerGroups107 ThirdScaledDemand107 ThirdRobustGrid107; do
  lean -j1 -M3350 -DwarningAsError=true --root=src -o "obj/$m.olean" "src/$m.lean"
  leanchecker -v "$m"
done
```

Observed successful runs, excluding queue time and failed drafts:

| Module | Build s | Peak KiB | Replay s | Peak KiB |
|---|---:|---:|---:|---:|
| ThirdReserve107 | 2.446 | 1,770,728 | 5.366 | 1,522,024 |
| ThirdOwnerGroups107 | 2.938 | 1,767,268 | 5.510 | 1,521,208 |
| ThirdScaledDemand107 | 3.949 | 3,158,064 | 6.774 | 2,752,704 |
| ThirdRobustGrid107 | 7.420 | 3,249,084 | 8.314 | 2,775,120 |
| **Sequential total / maximum** | **16.753** | **3,249,084** | **25.964** | **2,775,120** |

The reported axiom set for the scalar theorem is `propext`,
`Classical.choice`, `Quot.sound`. The per-module `leanchecker` runs
replay against imports; they are not a clean-room recheck of every
upstream proof and do not assert official checker acceptance.
