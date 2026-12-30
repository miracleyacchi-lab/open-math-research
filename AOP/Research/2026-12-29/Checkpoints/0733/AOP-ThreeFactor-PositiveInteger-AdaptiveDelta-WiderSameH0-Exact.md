# Positive integer window: widen δ without increasing bounded H0

30 December 2026. Exact arithmetic improvement of accepted V11 positive integer gate (source AOP-ThreeFactor-ExplicitCutoff-V11-UniformCap-ExactBoundedTail-And-WiderWindows-Proof.md §2). Same actual rounded typed-base and bounded-h tail geometry. No numeric cutoff.

The earlier proof holds for ANY rational 0<δ<A-1, not only fixed δ=1/4: choose eps=min(δ/(8A),1/[4(kstar+2)]), E0=max(ceil(g/(A-1-δ)),(n+1)(d+1)), H0=ceil(E0/(n/A)). True K/E<=A−δ for h>=H0, K/c<=2eps<=δ/(4A), F/c<=δ/(8A), so exact stack room
 Af-(Q/E+2)K >= δ c−(3A−δ)K−(A−δ)F > δ c/8,
and ratio gates, actual dimensions as original. None of these inequalities use δ=1/4 except its membership in (0,A-1).

Compute baseline E0 at δ_base=1/4. Now choose
      δ*=A−1−g/E0.
Since E0>=ceil(g/(A−1−1/4)), δ*>=1/4. Since g>0, δ*<A−1. Exactly g/(A−1−δ*)=E0, so recomputing E0 gives SAME value (already >=(n+1)(d+1)). Hence H0 unchanged, but eps can be strictly larger, and ceil(C/eps), ceil(8AF/δ) decrease. Recompute exact s_plus, verify s_plus<n−1, and recompute bounded-h/E finite gate across that larger but still compact integer range. It may grow by width constants; this is an alternative, not a claim smaller every component. For a fixed nominal integer density use minimum eps of its two exact orientations as always. The larger δ* is particularly useful in n2 when E0 determined by (n+1)(d+1), leaving large raw stack slack without increasing bounded h. No unsupported new raw/typed theorem or numerical global B.