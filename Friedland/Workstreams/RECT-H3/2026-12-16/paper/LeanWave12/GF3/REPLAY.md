# Two perfect-rank a7 short seeds

## Exact scope (not full Lean theorem)

* `(7,39,40)`, rank 130, E=143: 40 contiguous third-coordinate owners; 90 donors in 10 disjoint 4-slice groups. All external exact owner kernels of dimension 99; each donor block is 396×396.
* `(7,70,72)`, rank 240, E=250: 72 owners, 168 donors in 24 disjoint 3-slice groups. All external exact owner kernels of dimension 175; each donor block is 525×525.

Both are new direct modular witnesses independent of the paper's derivative rank computation. No floating point is used. The paper's original certificate records instead reduced GF(1009) matrices of size 510 and 1488 with seed 1; this capsule starts from the same target formats and uses genuinely different GF(3) witnesses.

## Mathematics of the partition

For a∈{7}, normalize the first entries X_t[0],Y_t[0] to 1. The actual first- and second-factor derivatives take the coefficient directions with index >0; the omitted radial directions are not required. With c owner labels (one in each slice), their third coordinates are the c basis vectors; the donor coordinates Z are supported within the groups in the records.

Let R be the radial pair matrix, Q its quotient and S a section verified by QR=0, QS=I and [R|S]B=I. Project the normalized first/second tangent columns through Q to obtain G_t. On each slice, an owner solves all vectors whose H_k coordinate is zero, because H_k G_k=0, H_k S_k=I and [G_k|S_k]B_k=I. Remaining H_k coordinates are solved by donor blocks Z_tk H_k G_t. Their checked product with the inverse is I; outside blocks the actual weights Z vanish. Solve donors, then owners, then the radial coordinates to obtain an actual tangent right inverse over GF(3).

The Lean transport implements this argument with full first/second arm vectors so it can be applied to the normalized selection by extending the selected certificate coefficients by zero. It checks every abstract transport hypothesis in the statement; the remaining concrete rendering tasks include projected arm and owner identities, unchanged witness-to-block identification, and assembling all concrete blocks.

## Reproduction

Dependencies: Python 3, NumPy. The slow steps use integers only and a single BLAS thread. Decompress the base witness archives or rebuild deterministically:

    OPENBLAS_NUM_THREADS=1 python search7blocks.py 39 40 130 3
    OPENBLAS_NUM_THREADS=1 python search7blocks.py 70 72 240 3
    OPENBLAS_NUM_THREADS=1 python factor7.py GF3-7-39-40.json GF3-7-70-72.json
    OPENBLAS_NUM_THREADS=1 python replay7.py factored-GF3-7-39-40.json factored-GF3-7-70-72.json

Lean pinned to Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Under Mathlib's Lake environment compile with `-j1 -M3072 -DwarningAsError=true`, one module at a time, retaining the topological dependency list. `KernelBool` assigns the literal Eq.refl Bool.true; there is no native computation assumption and the kernel checks the equality. Do not infer either concrete GridSpan from the conditionally verified generic transport or the independent numerical checks.
