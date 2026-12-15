# Reproduction

Run `sha256sum -c SHA256SUMS`, then:
```
node module-v18.js | diff -u module-v18.log -
node half-arithmetic.js | diff -u half-arithmetic.log -
python3 -B fourier-arithmetic.py | diff -u fourier-arithmetic.log -
```

The first script verifies 1,242 rectangular local Cauchy seed
matrices modulo 1009, one maximum of 954 columns, covering all
101 reduced (q/v) with (2le vle18) and their partial rows.
The two other scripts check integer inequalities and local
Hall lower bounds, not full tangent matrices. The infinite rank
claims are proved in the papers and depend on the specified
actual-pair graph model and coefficient induction.
