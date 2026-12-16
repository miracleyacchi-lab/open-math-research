# Verified cyclic 13-head design and actual GridSpan

Use the checked Wave 22 arbitrary design build (SHA256SUMS digest c50692ee52ef0f78c283ae3214a9e12473d4766162bf3f50ae5b03f7f753e78f), Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Put verified dependencies on LEAN_PATH.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -j1 -M3500 -DwarningAsError=true --root=. -o PencilSteinerThirteen.olean PencilSteinerThirteen.lean
    leanchecker -v PencilSteinerThirteen

There are two base triples, {0,1,4} and {0,2,7} in ZMod 13. Their ordered differences are exactly the twelve nonzero residues. The fixed certificate checks only these twelve representatives and the two distinctness inequalities. For arbitrary i≠j, take the certificate for j−i and translate its triple by i−u; its first two translated elements are i,j, and its third distinctness properties are preserved under translation. This yields the exact line-cover theorem symbolically, on 26 translates with 6*26=13*12, without a heavy finite pair search or a tangent rank experiment. Equality of finite sets follows from the verified permutation under translation.

The compiled/replayed main theorem grid_thirteen proves GridSpan for (13+3*d,13+3*f,3*n) when 13*n≤r and 3ab≤3*r+13*L a b. This is an additional head order not provided by the binary projective sequence, not a proof for all remaining formats.
