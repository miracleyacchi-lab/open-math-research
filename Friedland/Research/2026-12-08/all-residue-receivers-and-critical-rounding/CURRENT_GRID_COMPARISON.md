# Current reciprocal-grid comparison

2026-12-08. Read-only comparison at main
`74fc395d001a2b7211181d133571c20a8bfad6ee`.

Read: all of `reciprocal-rational-grid/PROOF.md` (Sections 1–3 and
verification/scope), its complete 101-line `verify.py` and 21-line
`VERIFICATION.txt`, the complete 29-line arithmetic Lean file, and only
the newly added ledger section. No verifier, rank computation, or Lean
build was rerun.

The proof's SHA-256 is
`a09c8f82257dbd3e888624586ee40c6b0dede55c20639ece4811f8c961e41a5d`.
Verifier SHA-256:
`443315810dd5193138e2c425f585fd521514df3272bfce3e85a93fce24d28f40`.
Lean SHA-256:
`e5c4cb94ae6b0f1a9325f5c51c3f4e05a2690305dbc60162fd7b8daea58dfa95`.

**This does not close all a=9, m>=9.** Among its five certified grid
families, the original odd square range intersects only the reciprocal
1/5 family, at `m=2a+1`. The 1/4 family forces even a. Rational 2/5
and 2/7 also force even a; 3/7 gives `a=3(m-1)/2`, incompatible with
`m>=a>=9`. Swapping the first axis does not add cases: reciprocal
growth would require `(n-2)m=a-2`; the three rational grids would require
`n|a,m` and hence `n|2u`, which none satisfies.

At `(a,m,r)=(9,19,73)`, our independent gate also holds: H=288,L=36,
t2=16,t3=24,C*=72. At `(11,23,106)`, the grid applies while our gate
fails: H=423,L=44,t2=20,t3=29,C*=107. Thus the grid is a complementary
construction, not a proof that the remaining allocation gap disappears.

The arbitrary-n/rational statements reduce to finite bases whose
nonvanishing is not generally established. The new local growth rank
formula neither assumes nor supplies our all-residue/all-probe f3
theorem. Our frozen dependencies are unchanged. The three Lean results
are polynomial counting identities, not geometric rank proofs. The
stored verification reports are retained as source results, not newly
independently reproduced certificates. No literature-priority claim or
all-format conclusion follows from this comparison.
