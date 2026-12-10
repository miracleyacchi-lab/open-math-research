# Verification

- Exact BigInt arithmetic replay: 490 (d,m) cases, 25725 blocks; d=3..100, widths T,T+1,T+2,T+101,T+1000000. All rank, count, carry, and gate bounds passed; minimum carry slack 0. Finite replay is not proof of the infinite quantifier.
- The general algebraic derivation is recorded in PROOF.md; both Lean files are new, uncompiled proof candidates. Existing geometric dependencies are not promoted to verified by this commit.
- No local Lean/lake or complete checkout. API scope, exact parent, target routing, active imports and changed blob limits checked; full guard scripts not run locally. Strict normal CI remains unchanged.
- No official checker/PR creation; H1 existing PR227367 open, H2 unsubmitted. Previous CI not canceled manually.
