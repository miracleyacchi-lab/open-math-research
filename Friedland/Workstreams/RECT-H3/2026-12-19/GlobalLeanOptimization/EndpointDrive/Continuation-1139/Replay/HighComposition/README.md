# High Case 3a after accepted D7: exact dependency and finite alternate

## Accepted inputs, not a new official composition

The exact highest checked root seen here is
`official_after_a17_fifth_d9_and_d7_1104 :
H3Exact ↔ Ends scopeAfterA17FifthD9AndD71104`, object
48e5bc053b15436ceefbcfbdb63bebb8c89b76ccc212c5d84ea5050ab9267689.
The frozen, separately checked all-high input is
`valid_case3a_high_split_minimum_0925 : Valid sharedSpineCase3aHighHit0848`,
object 06a18e93dfbb52562bcdc5b7a3848d228f820388770c5e4d5b83af3d51155e16.
The target right side is `Ends (afterHit scopeAfterA17FifthD9AndD71104 sharedSpineCase3aHighHit0848)`.
The exact D9 predecessor/full-high same-closure join already failed in the strict interpreter at 3,472,372 KiB. D7 adds 13 legacy objects, 9,180,472 B, without deleting any of the 367 high-only modules (213,206,088 raw asset bytes). This is a dependency comparison, not a new max-RSS measurement. No D7/full-high check was repeated.

The source-level declaration path is:
1. `valid_case3a_high_split_minimum_0925` applies `case3a_local_grid_minimum_0925`.
2. This applies `case3a_local_grid_abstract_0848` using the **proved** `case3a_complex_alg_closed_minimum_0925`.
3. The latter abstract theorem calls the real `SharedSpine.Literal.actual_case3a_grid`, after an exact half-width conversion.
4. The actual body explicitly calls `actual_case3a_literal_witnesses`, `actual_case3a_fixedP_at_original_normal_maximum`, `actual_case3a_schubert_from_fixedP_maximum`, and `actual_case3a_grid_from_native_point`. These enforce common literal variables/point, not replaceable by a type-identical conditional wrapper.

Inlining the frozen Valid (4,200-byte object) and its local abstract/standard wrappers is not substantive reduction: old Third387 is already on the D7 path, and actual geometry + checked closure instance are still required.
A source-header edge-dominator census (first-hit object hashes, no alternate frontend) identified three concrete active replacement seams:
* `polynomial_image_proper_of_card_lt` uses `TranscendenceBasis` through actual Schubert elimination: 19 modules / 13,521,568 raw bytes exclusive to that edge. A legitimate narrower implementation would prove the same statement by counting bounded monomials: inject target exponents in `[0,M]^T`, send by polynomial substitution, and compare linearly independent images against the source exponent box `[0,DtM]^S`; choose `M=(Dt+1)^s` for `s=|S|<|T|=t` and maximum coefficient total degree D. This is a proposed proof architecture, not an implemented substitution.
* `matrixSpectrumGuard` uses a resultant after actual shifts. Its active edge to `Resultant.Basic` uniquely reaches 4 modules / 8,359,936 raw bytes. A narrow proposed replacement is an explicitly sized Sylvester coefficient map determinant plus the same nonzero ↔ coprime statement and map/evaluation compatibility, not dropping the polynomial simple-spectrum gate.
* `fixedP_simple_shift_eigenbasis` uses `Eigenspace.Charpoly` for independent actual eigenvectors: 10 modules / 8,108,264 raw bytes exclusive to that edge. A replacement still must yield one basis with distinct eigenvalues on the **same** literal shifted numerator selected by all guards; stand-alone diagonal examples are insufficient.

A source `HighDeclarationAudit1139.lean` stages a stock Lean constant-graph readout, which would be read-only metadata rather than a proof checker. Its guard preflight stopped before Lean; the table above is static source-level attribution, not executed compiled proof traversal. No attempt to patch the frontend, change trust, replace old object hashes, or lift memory constraints.

## Distinct D10 finite pilot only

High guard forces `b ≥ 2a+16`; smallest possible `(a,b)=(13,42)`. For these dimensions the exact high/half-width window is `403≤c≤406`, `R=483`, `L=53`, `E=63`, `d=10`. At c=406 next rank is 484, and previous integer high test fails (left side 231, slack 21). The prior broad matching gates fail arithmetically: products [546,5278,17052] exceed [536,2985,9849]; spare gives [17052,5278] > [16985,5070], while the three pencil orientations fail respectively the 3-slot floor, dimension budget, and even-slice requirement. The exact full D7 live theorem is **staged** in `Case3aHighD7Frontier1139.lean`; shared guard stopped that preflight before actual strict Lean or independent kernel.

A different proof architecture is necessary to use the simple D7/D9 disjoint colour-block family at this pilot. A group with d donors/o owners has d+o≤42. Let m_g count its marks on colour g and s_g count its slots. The local row count demands d(s_g+1)≥d+o−m_g for each of 11 colours. Summing, with 52 slots and d+o marks, gives 10(d+o)≤63d. The two bounds imply 4o≤21d (d≤6 by integer rounding; d≥7 from d+o≤42). Across 77 donors this permits at most404 owners, strictly less than406. This is an obstruction only to that chosen disjoint implementation, not to H3 or to an overlapping/BAND witness. Conditional arithmetic obstruction is staged in the same Lean source.

The exact unmodified BAND integer checker already succeeds on this **single finite D10 endpoint** over GF(1009), seed1/lag0: 77 windows, max active width62, 4060 newly introduced slice-normal coordinates, zero terminal kernel. Observed wall4.857 s, resolved process peak8192 KiB. Raw run stdout/trace SHA and inputs are recorded. This is C evidence, not compiled characteristic-zero transport, fixed-mark GridSpan, or a new official exclusion. Preserve the complete raw trace without expanding/rechecking individual numeric windows.
The needed formal links are exactly: all 483 pair rows against one N, 406 real slice kernels (dimension10), 77 successive carry/full-kernel readbacks using that identical N/roster/weights, terminal zero, existing characteristic-zero lift, then endpoint plateau projection and exact D7-root consumption. None is asserted by this finite run alone.

Reproduce the finite run using a C++17 compiler:
```sh
g++ -O3 -std=c++17 inputs/BandFiniteGenerator.cpp -o ./band-finite
printf '13 42 406\n' | ./band-finite > band-d10.out 2> band-d10.trace
sha256sum -c C-SHA256SUMS
```

The optional stock scripts require their pinned archived workspace and the shared guard. Failed preflights are not certificate failures. No existing accepted work was rerun.
