# C: independently rerunnable 10 × 154 × 155 mixed-radix inputs

This packet replaces a much larger prospective 94-orbit, one-anchor
specialization by a 251-orbit, **no anchor** certificate search. The
critical count is 3·251=753, and the budget misses exact equality by
one: 753·317=238701 and 10·154·155=238700.

For coordinate (i,j,k) use index i+10·j+1540·k. Its residue modulo 251
gives a degree with 951 coordinates, except degree 250 with 950.
All 251 exact GF(5) matrices have full row rank when independently
specialized as prescribed by seed320.log; replayed320.log records a
fresh C++ calculation on every degree. This fact alone does **not**
supply a common integer grid, a Lean theorem, or a submission result.

Reflection (i,j,k) ↦ (9−i,153−j,154−k) sends h to 249−h modulo 251.
Thus 0..124 and 250 suffice, by the previously formalized
OrbitFiveRadixSound29.has_block. The single fixed degree 250 is included.
The generator emits 126 ordinary Lean proof candidates and a separate
GridSpan terminal. Arbitrary bytes can be supplied to the verifier: Lean
reconstructs the actual products. Packing eight GF(5) digits per group
for syntax only does not change the three labels or tangent weights.
The seed search, inverse generator and serializer confer no proof status.
Check the separate checked packets for actual Lean receipts and status.

## Reproduce the exact finite computation

Use C++17, Python 3, NumPy and one CPU thread. Source hashes and output
logs are listed in SHA256SUMS. The layout is test0.in.

    sha256sum -c SHA256SUMS
    c++ -O3 -std=c++17 replay.cpp -o replay
    ./replay seed320.log 1 < test0.in > independent.log
    cmp independent.log replayed320.log

Optional deterministic seed search reproduction (not needed to replay):

    c++ -O3 -std=c++17 fixed_nonzero.cpp -o search
    ./search 5 320 251 < test0.in > seeds.out
    cmp seeds.out seed320.log

## Generate the literal proof source

    c++ -O3 -std=c++17 fast_inverse.cpp -o fast_inverse
    OPENBLAS_NUM_THREADS=1 python3 generate.py out 0 126
    (cd out && sha256sum -c ../SOURCE_SHA256)

The inverse generator uses the same first available pivot order as direct
row reduction; Python checks every product before serialization. The
separate Lean proof files, not this directory's arithmetic logs, are the
objects to check. The source manifest is for reproducibility, not evidence
that any candidate passed. Compile only after the imports listed in
INPUT_SHA256 are available. Use Lean 4.33.1 and mathlib
0df444a360eaa60ab8c11dca51a86af692955474; ordinary Lean kernel checks
are required for each module in mixed32.order and then the terminal.
