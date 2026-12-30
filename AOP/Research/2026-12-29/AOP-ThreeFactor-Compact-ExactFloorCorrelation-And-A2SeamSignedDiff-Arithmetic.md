# Exact compact floor correlation and A2 near-square seam signed differences

30 December 2026. Arithmetic-only strengthening candidate of V19 normalized rational interval checker. All actual geometric gates unchanged; no global B validation.

Write oriented B,c, s=c/B, alpha=a c/(B+c)-n, P=a-2, K=A c-r, g=nP, E=K-g, h=r-nB,z=B-h, Δ=abc-r(B+c+P), and true floor r. Put T0=1/B and epsilon=B(n+alpha)-r (not normalized δ); exact
    epsilon=(n+alpha)P/(1+s+P T0)+frac(abc/(B+c+P)).
Indeed r*=a B c/(B+c+P)=(n+alpha)B(1+s)/(1+s+PT0). Thus epsilon lies base fractional term plus [0,1] (closed safe enclosure). For any B>=M, enclose T0 in [0,1/M], s from exact rational alpha interval, and evaluate epsilon-unit interval as above; normalized eps=epsilon T0. This strictly sharpens previous eps interval [0,C/M] while remaining exact even at perfect fractions and closed endpoints. For nominal M=0 code T0=0 (used only nominal arithmetic), eps=0 exactly. All previous norm formulas for K,E,H,Z,W,f,Dn etc unchanged.

For A2 seam source fixed k=n-1 (or same valid k), z0=z-k h, m0=ceil[(hF+Δ)/E]. Its required integer support bound uses Diff=|h-(z0-m0)| and Lmin=min(h,z0-m0) to prove Lmin-1> (m0+1) Diff. Previous interval upper separately took abs(h-z0)+pad; immediate stronger bound is absolute maximum of SIGNED (h-z0)+[0,m0_upper/B]. We can sharpen further using exact common floor correlation.

From exact identities
 h/B=alpha-epsilon/B,
 z/B=1-alpha+epsilon/B,
 E/B=alpha s+(epsilon-g)/B,
 Delta/B=epsilon(1+s+P/B)-(n+alpha)P,
 F=(n+1)P,g=nP,
one obtains by straightforward expansion
 (hF+Delta)/E-(k+2)epsilon
  = { -g(1-alpha) +epsilon[1+s-(k+2)alpha s]
                  +epsilon/B[(k+1)g-(k+2)epsilon] }/(E/B).
Thus bracket b0=m0-(k+2)epsilon lies this exact rational expression plus [0,1] from ceil (strict <1 but closed safe). Then exact
 (h-z0+m0)/B=(k+2)alpha-1+b0/B,
 (z0-m0)/B=1-(k+1)alpha-(b0+epsilon)/B.
Evaluate rational interval expressions using the joint available alpha and epsilon-unit enclosures, T0 and exact positive E normalized interval. This yields a second valid signed Diff upper and z0-m0 lower. Take min of upper bounds and max of lower bounds, and retain exact m0 upper ceil and all other prior A2 seam support constraints. This is an exact simultaneous inequality implication, no nominal rank continuity assertion. If exact per-shape norm lacks these extra interval fields (old dispatcher), fallback to previous signed Diff interval; source gates remain conservatively valid. No new physical scope.