# Fourier typed allocation and stationary consumer

This packet has two independent low-cost modules. It preserves the actual
third-axis marks and uses the earlier allocation and stationary proofs. It
does **not** supply the pure-arm injectivity premise or assert FORTYEIGHT
or H3.

## Literal allocation

`FourierLiteralAllocation129` equates the complementary floor with literal
`expected` and replaces the temporary arithmetic `E` by `deficit`. For a
strict \(10\le a\le b<c<(a-1)(b-1)\) format with \(c>L\),
`FourierAllocation129.exists_of_strict` supplies a plan with a finite common
batch index, widths, loads, every coded-arm gate, sum constraints and
literal capacities \(\lfloor eE/b\rfloor\). The label and third-coordinate
equivalences are the disjoint consecutive partition of the **entire**
\(\operatorname{Fin}(R)\) and \(\operatorname{Fin}(c)\), as certified by
the two offset theorems. This includes zero-load blocks, since their
\(\operatorname{Fin}(0)\) fibres are empty. For each selected block
`exists_capacity_embedding` extends its label injection to the entire
legal capacity, **retaining** every assigned label. In geometric use
the \(R\) genuine radials remain present: the extension does not truncate
the pair marks.

## Conditional stationary handoff

`FourierStationaryHandoff129` verifies the actual Jacobian relabeling and
the orbit-weighted extension of one true velocity at maximum Jacobian
rank. It adapts the checked generic maximum-rank section and orbit
weights to the existing `Mixed.rawJac` without importing the long legacy
terminal chain. From four principal opens on the **same** marked triples
(coded pure-second injectivity, an actual nonzero pair component, radial
independence, and maximum Jacobian rank), the theorem
`nonstationary_word_from_code129` produces a polynomial velocity word.
Its outputs are precisely the relabeling equivariance, actual kernel at
every placement, and the existential first activity with nonzero first
mark required by the mixed selector. It does not claim the other selector
hypotheses such as the full-plane lifts or the common contact dimension.
When applying it at a strict format, set \(r=\texttt{expected}\ a\ b\ c\);
the theorem is intentionally reusable for arbitrary actual \(r\).

In particular the fix is not a circle: the batch geometry must still
prove a geometric principal-open witness for `FourierCodeOpen129`
(versus merely counting eligible labels). The actual pair-motion premise
comes from the existing FullActive argument, not from this conditional
consumer. This is not a full H3 replay or official check.

## Replay

Put the verified Lean and leanchecker on PATH. Set
`RESEARCH_LEAN_PATH` to the colon-separated archived object roots for
StationaryFourierCapacity127, MixedContactStationary and its imports,
Target and its imports, and the pinned mathlib. Set `LEAN_LOCK` to the
shared verification lock used by all runs. Then:
```sh
bash replay.sh FourierLiteralAllocation129 FourierStationaryHandoff129
```
The replay serializes through the shared lock and checks 4,450,000 KiB
MemAvailable before compilation and independent kernel replay. Compiles
use `-j1 -M3350`; both stages have individual timeouts. The included
fingerprints identify direct existing source/object inputs. Text receipts,
not compiled executables, are listed in `SHA256SUMS`.
