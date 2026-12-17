# Stationary Fourier: certified finite periodic source/sink solve

The modules formalize the cyclic step of the pinned paper decomposition at 3213042, not the physical quotient construction. They are independent of the experimental tensor-code archives, and use only the existing Lean/Mathlib toolchain.

1. **FourierCycleZero129.lean** proves that a nonzero value at a source cannot survive to the next periodic source: induction gives a signed window sum of exactly one, and the next source would make it two. At a sink the preceding and current values both vanish. From any known zero, forward propagation and periodicity force every value zero. In a cycle with no source or sink, the homogeneous return product, assumed different from one, rules out a nonzero value. This covers a sole source (periodic repeated visit) and a sink occurring at time zero (use its positive-period visit).
2. **FourierFloorWords129.lean** defines the arithmetic word by a ceiling difference. It proves exact first-period membership in the sampled floors, periodicity without dividing by the word length, telescoping of arbitrary windows, the ceiling upper bound, and the paired bound from cross-multiplied density. Empty words are included.
3. **FourierWordCycle129.lean** attaches source \(I\cap D\) and sink \(I^c\cap D^c\) to the two exact words, proves their common period \(eb\) and signed window bound, and applies module 1. Its density lemma proves \(sb+e\lfloor b(e-s)/e\rfloor\le eb\). Using period \(eb\) needs no coprimality: a shorter orbit is simply visited repeatedly.
4. **FourierScalarCycle129.lean** transcribes the actual homogeneous scalar equations after the Fourier changes of basis. Its input states exactly the two support restrictions, \(h_+=uh+z_+\), \(v_+=h_+-wz_+\), a nonzero \(u\), and nonzero/nonunit \(w\) at tagged positions. It constructs the ordinary multiplier \(u\) and the marked multiplier \(uw/(w-1)\), proves the sink conditions, and obtains \(h=z=v=0\). Periodicity of each sequence is explicit to account for the time-zero coefficient. The monomial-product identity supports a choice of \(u\) avoiding the no-event return condition.

The **return-product premise** is intentionally explicit in modules 1, 3 and 4; it is not claimed from the arithmetic bounds. This package also does not construct the paired physical chart, prove the Fourier basis on the original tensor coordinates, build a genuine tangent minor, or prove unrestricted H3. No pointwise numerical certificate or external checker was used.

## Replay

Run ./run.sh FourierCycleZero129 FourierFloorWords129 FourierWordCycle129 FourierScalarCycle129. Each invocation of Lean or leanchecker is strictly bounded, -j1, warningAsError, and serialized by the shared lock, with MemAvailable ≥ 4,450,000 KiB before starting. The per-module independent check is not the official checker. Direct paper and toolchain provenance are recorded in SOURCES.tsv. Only publishable sources, scripts and logs are hashed in the final registry; generated olean files are local compiler cache.

## Checked outcomes

| Module | Strict build (s / KiB peak) | Independent replay (s / KiB peak) |
|---|---|---|
| FourierCycleZero129 | 3.020 / 3,364,264 | 3.543 / 2,963,944 |
| FourierFloorWords129 | 3.850 / 3,377,800 | 3.567 / 2,965,592 |
| FourierWordCycle129 | 2.973 / 3,363,376 | 3.344 / 2,965,732 |
| FourierScalarCycle129 | 3.073 / 3,366,200 | 3.328 / 2,965,764 |

All strict builds and independent replays exited 0. Exported declarations use only the standard axioms propext, Classical.choice, and Quot.sound (some use fewer).
