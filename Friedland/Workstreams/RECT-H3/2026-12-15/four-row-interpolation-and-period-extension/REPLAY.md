# Exact replay

From this package, use Bash, Python 3, and Node.js:

```bash
set -eu
sha256sum -c SHA256SUMS
diff -u even-four.log <(python3 even-four.py)
diff -u check-odd.log <(python3 check-odd.py)
diff -u radial-extension.log <(node radial-extension.js)
diff -u generic-pinning.log <(node generic-pinning.js)
diff -u positive-t45.log <(node positive-t45.js)
```

The even four-row script verifies 44,471 routing instances, including 42,891 nontrivial shifts, 605 exact budgets and 252 finite-field regressions with maximum rank 552. It checks genuine derivative equations and bin rank, not every original universal Jacobian. The odd script checks the exact budget equivalence in an explicitly bounded scan and the arithmetic of example instances; the infinite statement and missed-family formula are symbolic.

The radial extension script checks 121 base allocations (44,894 tiles), 484 exact period identities and three pinning models with 94,608 pinned entries and 671 exact reduced residual minors. These are not large full-tensor rank calculations. The extension itself is proved by filling the actual projected columns for each new coordinate. No statistical or finite-to-infinite extrapolation is used.

The separate generic pinning replay computes finite-field ranks 24, 66, 82 and 136 of normal maps in four models whose internal first vectors cannot form a basis. The characteristic-zero normal-surjectivity argument proves the claim for generic inputs under the stated hypotheses independently of these samples.

For t=4,5 the 847-input-class exact arithmetic proof leaves 391 bounded and 249 unbounded tails after the existing short-axis/boundary results. Its 21,074 affine scalar gates are checked by initial value and slope, not by an upper truncation of L. Rank and orientation conclusions follow from the paper argument.
