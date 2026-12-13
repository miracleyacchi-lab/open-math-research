# RECT-H2 Fourier cyclic swap: measured CI repair (2026-12-14 JST)
Canonical proof 2c864453 §2(a), §6; cdf0c916 §2. Both reread in full. Main base abcad2a4baa490f487e0b76bf460bfedaffc93be; original file blob 4525b53188c8568b55b29babeb99652c9b2bec74. Official H2 source blob e14cfa345c4ce68b585750a8d302e50e45d18b4e confirmed; official checker read; related descendant PR #184372 open, unmerged (not proof of this endpoint).

## Measured evidence
Run 49124513302 job 151113112100, strict build of FourierCyclicSwap at ea37f9d, exit 1. Error 120:58: goal (b (s k) - a k) % L = displacement L a b s k after swap rewrite. Error 193:4: add_lt_add_left returns wrong summand order. Warnings 30:8 unused Fintype, 167:0 unused DecidableEq. Fix by making both sides explicit, linarith only [hq], and narrowing typeclass scopes. No theorem hypothesis changed except removal of unused instance binders. No linter suppression. The failed build's sorryAx reports are elaboration recovery, not certified declarations.

## Source map / dependency DAG
cdf0c916 §2 uncrossing -> FourierUncrossing.uncross -> FourierCyclicSwap.swap_descent -> minimum_no_descent / nat_cost_lt_of_descent -> exists_minimum_no_descent -> inactive FourierCyclicOrder -> FourierMinor.det_ne_zero_of_unique_min -> §3 Hall and Fourier transforms -> canonical §2(a) rank -> castling and §3/4 structured elimination -> §5 actual factors, §6 common-factor gluing and finite grid.
FourierUncrossing and FourierMinor prior focused success 49119107174; current repair not kernel-verified. No activation of dependent drafts until measured check succeeds. Full dependency audit and official proof incomplete.

## Scope / limitations
Only existing RECT-H2 module and new immutable route metadata/note; root import and focus unchanged. No square, H3, shared, workflow, toolchain or other automation edits. Local Git DNS unavailable and Lean absent. Full local guards not executed; scoped path, regular text, size, metadata and forbidden-token review only. CI must run strict preflight/build/kernel/axiom checks. No official submission.
