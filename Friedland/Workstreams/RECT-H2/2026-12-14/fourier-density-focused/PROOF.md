# RECT-H2 — original Fourier density arithmetic, focused registration
Exact target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2, official definition blob e14cfa345c4ce68b585750a8d302e50e45d18b4e.
Canonical original 2c864453cf1c21eb6a62743121b5834ac26ce89e §§2, 6; direct cdf0c916c12772c4d259d2aad4864ec9f3d29635 §§2–3. Both read in full. Promote the previously saved FourierDensity draft (2026-12-14 iteration 33), no new geometric construction. No unconditional endpoint claim.

## Source mapping and remaining DAG
| Original | Lean declaration / obligation | Status |
|---|---|---|
| cdf0c916 §2 | FourierCyclicOrder.same_window, equal_total_noDescent, unique_minimum, band_det_ne_zero | focused strict success at 2a8940a89e812ff643d11731b9b92a4f7b41e2bd |
| cdf0c916 §3 | FourierDensity.floor_add_ge_ceil | draft promoted; not yet checked |
| cdf0c916 §3 | FourierDensity.balanced_interval, indicator_sum | draft promoted; not yet checked |
| cdf0c916 §3 | cross-density ceiling comparison, periodic counts, cut at omitted vertex, disjoint connected components, Hall matching | remaining |
| cdf0c916 §3 / canonical §2 | Fourier basis and orbit rank, monic normalization and actual evaluation | remaining integration |
| canonical §2(b), §2.1, 206ad431 | castling, structured polynomial kernel/evaluation realization | partial prior formalization |
| canonical §§3–4 | long-short elimination, HIGH/LOW secondary paths, parity deformation | remaining integration |
| canonical §5, b96e7b6, b2e8c890, df3d7432, 65f284ab | joint actual Laurent pole/extra labels, diagonal Hall–Rado, lifts | remaining integration |
| canonical §6, f1228468, c8501590, 1e8b6210 | outside strip, adjacent and narrow strip branches; shared factor gluing, grid degree 6bc | remaining unconditional connection |
| exact H2 | fixed Fin(6bc+1) factors before every complex T | not certified/submitted |

DAG: uncrossing + cyclic swap + minor -> unique matched minor; density + periodic interval union -> Hall -> Fourier rank -> castling -> structured rank -> long/short and odd deformation -> actual joint prescription/diagonal lift -> unbalanced repair. Combine outside-strip and inside-strip coverage with common-factor polynomial opens and finite grid -> exact H2. No additional sufficient conditions.

The arithmetic is the original remainder argument: for x=ell*u, gcd(A,u) divides x mod A; nonzero remainder is at least gcd. Thus m*u>=A-gcd gives floor((ell+m)*u/A)>=ceil(ell*u/A). Balanced interval estimates follow by Euclidean division, and indicator sums telescope. The final Hall argument still needs proof of component coverage and comparison of two densities. A local inequality alone is not a matching theorem.
