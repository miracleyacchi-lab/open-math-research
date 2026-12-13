# Adjacent-width integration into the original assembly

Original dependency f12284686f07989da9e57bb7c3d0bb9f8e0d3c00 §5 separates s=c-b=1, invoking the common-column proof (c8501590fc9141b0284fc1a4922fe5e88107041e, 1e8b6210f2b39bc084ecbb5bd004b6b9ea110328). Official target blob e14cfa345c4ce68b585750a8d302e50e45d18b4e.

`AdjacentWidth.adjacent_complex` now directly supplies that entire branch in `PaperAssembly.complex_of_paper_gates` (commit b8d6c42814fe47a5928a4800f2ff65938ca76f3a); synchronize the `outside` hypothesis of `UnequalFloorWitness.exact_of_four_gates` and `DenseSupportWitness.exact_of_three_gates` to b+1<c. Existing `dense_gate` and `unequal_gate` unchanged. Remaining endpoint conditions: nonadjacent outside strip, aligned, unbalanced. No new geometric construction, no weakening of H2Exact, no extra module, no changes to root imports or other workstreams. Source-level integration only, strict CI pending; no local Lean execution, no official submission.
