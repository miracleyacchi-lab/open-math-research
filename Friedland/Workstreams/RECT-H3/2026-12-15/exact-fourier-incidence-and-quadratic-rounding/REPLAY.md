# Reproduction

Run `sha256sum -c SHA256SUMS`, then
```
python3 -B budget.py | diff -u budget.log -
```
The script verifies exact integer arithmetic for block budgets and perfect-family samples. It does not compute original full tangent matrices; the rank is proved by the actual mixed-graph and local-incidence arguments. MODEL is the full proof used for the normalized local geometry, not a sample-dependent assertion.
