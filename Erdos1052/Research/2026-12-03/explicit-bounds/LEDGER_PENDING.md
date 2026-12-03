# Pending append — 2026-12-03 JST (not applied remotely)

Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. No remote operations. Prior forced_parent RUN.sh replayed; no recount. Concurrent priority unknown.

M: let X,Y,R be transfers, Y=floor(log2 5^X), R=2^(Y+1)/5^X. Sorted five-side prefix F_j=2^H_j5^T_j/D_j, s_j=X+T_j. Positive rational gap R-F_j>=F_j/5^s_j and tail R-F_j<R(N-j+1)/p_(j+1). Hence s_(j+1)<=2s_j+floor(log5((R/2)(N-j+1))). Define E_0=X and replace N by Y through Y steps: e<=E_Y<=5^X(X+floor(log5(3X))). No forest-shape/prime bound. Existing exponential-type estimates may overlap.

M: every charged prime-power cyclotomic packet with T>0 has F-1>1/(32*25^T) for arbitrary d,q (three cases using y=5^T/2^k and 2^d,2^(dq) thresholds). Disjointness implies sum 25^-T<32. B<=B0(X)=min(X,min_{M>=1}(32*25^M-1+floor(X/(M+1)))); also B^B<32^B25^X for B>0. Prior M2 gives Omega(u)<=2B for high t, <=2B+2 all H2 by prior low-parity lemmas. Thus O(X/log X) uniformly. High t can use X-2 and min with previous 2K.

C: 45 exact fixed-X forest cases X=1..15 all a, e>=41 and 8∤e. 468549 states and 89614 terminals; no relaxed hit. Independent integer cancellation, mask and sieve replay matches all depth counts. X>=16, lower bound only; may overlap earlier work. Beyond X15 timed out, not asserted. 23186 exact packet ratios, 100 recurrence rows, 3 actual controls. No Lean runtime; candidate only, zero new kernel acceptance. O: no absolute X,t,maximum odd factor Q bound, hence no a/H2 solution. Files in erdos1052_explicit_bounds_20261203.zip.
