# Three symmetric short seeds (paper plus exact arithmetic)

Apply the general proof in ../NineSymmetricBlock/PROOF.md to each witness with the common exponents checked by verify_atlas.py. Each exact modular determinant can be replayed separately with Python 3 (standard library only):

    for file in witness-*.json; do python3 verify_atlas.py "$file"; done

The accepted data give mathematical witnesses at (9,25,28), (9,63,65) and (9,85,88), not formal Lean terminal proofs. Combined with the Lean conditional short-axis routes this is enough on paper for both odd-width c=b+2 and odd-width c=b+3 bands. No covered set is removed from a Lean residual solely on these computations. The search log records unsuccessful parameter choices, not nonexistence results. NumPy is only required to rerun exploratory search.
