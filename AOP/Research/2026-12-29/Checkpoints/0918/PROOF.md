# Complete generic affine rank of marked vector (3,3,3)

This is a complete **marked leaf** classification, not the entire AOP conjecture. Mathematical (paper-level) consumer of primary AOP and independently audited exact high-owner leaf CP0886, no GF rank computation and no Lean. Source: Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191v3, Proposition 3.17(iv), primary PDF https://arxiv.org/pdf/math/0607191. It classifies expected rank truth for all marked projective (2,2,2) tuples, corresponding to vector (3,3,3). It gives exactly ten defective profiles up to factor permutation, so for every other tuple of s≥0 and nonnegative auxiliary counts a1,a2,a3, actual rank equals E=min(27,7s+3(a1+a2+a3)). The source's defective entries are only strict upper bounds in this dependency, not automatically exact rank deficits.

For the ten exceptional tuples (sort auxiliary counts), the retained actual rank computations are:
| s | sorted aux | raw expected | actual |
|---|---|---:|---:|
|0|0,1,7|24|23|
|1|0,0,5|22|21|
|2|0,0,4|26|24|
|3|0,1,1|27|26|
|4|0,0,0|27|26|
|0|1,1,7|27|25|
|0|0,2,7|27|25|
|0|0,1,8|27|25|
|1|0,0,6|25|23|
|1|0,1,5|25|24|

Eight use CP0886 all-width high owner exact formula, independently audited PROOF SHA 12cbd4bf3f3389eb0f208bc113b4029f0ea3a9243334bbbcd5661f1c7ea5fd8c. The remaining two have actual lower26 via the previously audited true marked split theorem consuming exact binary leaves, with strict upper26 from AOP Lemmas 3.15/3.16 or Prop3.17. TABLE-DAG.json contains every actual lower and upper derivation via the unchanged previously audited dispatcher (package SHA 3ca3e5a15d6140190208b89598396e0257347e37fbab1717d24bebaf55a74044). CP0883 binary all-count proof SHA 1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a. No arithmetic-only candidate is counted as rank. The proof logic is the existing exact child split theorem and actual leaf proofs.

The complete rank formula is therefore the table on listed tuples, expected elsewhere. Its coverage of unlisted tuples comes from primary AOP's exhaustive classification, not this finite list calculation. For axis permutations sort auxiliary counts because factor dimensions equal. The finite replay uses only the 10 known exceptional profiles, does not scan new dimensions, and GF is disabled. The actual rank of a defective (3,3,3) leaf is no longer a separate unresolved obligation in marked recursion. This does not imply all other ternary-width or more-factor marked ranks.

Commands: sha256sum -c SHA256SUMS; PYTHONDONTWRITEBYTECODE=1 python leaf333.py. It verifies the recorded proof DAGs and exact output table. Mathematical soundness uses the stated existing proof dependencies.
