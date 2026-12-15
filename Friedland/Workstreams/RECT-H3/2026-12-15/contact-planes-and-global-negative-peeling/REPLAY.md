# Replay and interpretation

```sh
python3 verify-contact-planes.py
python3 verify-wider.py
node check-pure-axis.js
python3 verify-projection.py
node check-bounded-small.js
node check-parity-packing.js
node parity-plan.js | node parity-local.js
node parity-plan.js --partner | node parity-local.js
node check-negative-beyond.js
node check-deep-cluster.js
sha256sum -c SHA256SUMS
```

- Contact-plane, widened-band, projection and pure-axis scripts check exact arithmetic constants or sample format inequalities only. The mathematical arguments, not those finite checks, prove their infinite conclusions.
- Bounded small-rank script enumerates necessary signatures by exact integer inequalities, then independently checks the **full genuine tangent matrix** of every remaining format by radial elimination over GF(1009). [Full output](bounded-small.log).
- [Parity packing](parity-packing.log) and [beyond-gate packing](negative-beyond.log) test integer budgets and matching, not the full matrices. The parity local tests replay both scalar systems at one normalized shared-star specialization with the distinct lift-radial convention. Their nonzero ranks supplement the paper proof and are not a full ambient Jacobian.
- [Deep-cluster replay](deep-cluster.log) checks 12 allocation samples beyond the enlarged peeled gate; it is not a full-rank finite-field check.
- No Lean verification, upstream submission, or official acceptance is asserted.

```text
contact planes: 25 rational constant checks passed
Wider band constants and selected-block example: rational checks passed.
PASS: 3009 exact checks; 1000 unbounded-aspect family samples.
projection cutoff 9 18 upper 2671/5832 lower 9/19 gap 1739/110808
projection cutoff 4 64 upper 53785951/122880000 lower 4/9 gap 2482147/368640000
positive-band comparison at 437: 312793/4608 derivative 11069/2304
bounded outer box: k<=435 a<=436 b<=1739 c<=2172
No enumeration of this box; no claim on the nonbounded branch.
{"cases":18,"splits":345444,"totalTemplates":70954,"totalBridges":9274,"tinySteps":8823,"perfect":4,"boundary":2}
{"a":14,"b":59,"c":60,"r":379,"chosen":0,"assignedHigh":1,"columns":894,"rows":954,"rank":894,"modulus":1009}
{"a":14,"b":59,"c":60,"r":379,"chosen":3,"assignedHigh":1,"columns":894,"rows":954,"rank":894,"modulus":1009}
```
