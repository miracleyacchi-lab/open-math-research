# Reproduction

Run `sha256sum -c SHA256SUMS` and `python3 -B check.py | diff -u check.log -`. The script uses standard-library exact rational arithmetic and checks finite endpoint controls and the higher-layer sample ray. The proofs of the infinite regions are in the papers, not the logs. No formal checker was run.

Also run `python3 -B check-bands.py | diff -u check-bands.log -`
for 72 additional exact endpoint controls in the two independent bands.
