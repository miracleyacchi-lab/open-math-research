# Multi-bridge doubled-reserve: uniform greedy budget with exact modulo-wrap slack

30 December 2026. Arithmetic strengthening of physical AOP-HalfDensity-PositiveF-MultiBridge-OppositeBoundary-DoubleReserve.md (must be independently accepted) and accepted greedy actual label runs. It correctly handles non-monotone run cost at modulo-s wrap; no assumption that |a-b| changes by at most1 there. Same actual per-pair common/reserve and individual cap gates (use old conservative cap if desired). 

Let m>=2 pairs in a literal group, q=m-1 internal boundaries between consecutive actual high label runs, s0=n+1>=4. Let a_i (start split-tail length) and b_i (end split-prefix length), each 0 if no split at that endpoint; initial a_1=0, final b_m=0. Every split boundary r∈[1,s0-1] contributes b_i=r and a_(i+1)=s0-r. Let B number of split internal boundaries and C_run number of runs of consecutive split boundaries (C_run=0 if B=0). Thus sum_i(a_i+b_i)=s0 B, and exactly B-C_run pairs have BOTH a_i,b_i positive.

Greedy allocate each first m-1 run maximum feasible integer L_i>=Lmin while leaving future minima, with exact cost P L_i+R|a_i-b_i|. All minima individually feasible by earlier conservative individual cap (cost<=P Lmin+2R s0). If constrained by leaving exactly minima, same earlier finish. Otherwise L_i+1 infeasible. If b_i<s0-1, next cost increase <=P+R (since b increments by1). If b_i=s0-1, next wraps to b=0, difference in abs = a_i-(s0-1-a_i)=2a_i-s0+1, so increase <=P+R(2a_i-s0+1). Therefore actual integer slack of this run is <=P+R-1+R d_i where d_i=max(0,2a_i-s0) if b_i=s0-1, else d_i=0. Only charge first m-1 slack; can upper bound by same d_i across all pairs.

For any pair with both boundaries split, min(a_i,b_i)>=1. If d_i>0 then b_i=s0-1, min=a_i, so 2 min-d_i=s0>=2. Otherwise 2 min-d_i>=2. If not both split, min=0,d_i=0. Hence
   sum_i [ |a_i-b_i|+d_i ]
    = s0 B - sum_i [2 min(a_i,b_i)-d_i]
    <= B(s0-2)+2 C_run.
Since C_run<=min(B,q-B+1), s0>=4, and q>=1, the latter <= q(s0-2)+2. Indeed for B<= (q+1)/2 use ≤s0 B <= s0(q+1)/2 <= q(s0-2)+2 (q>=1,s0>=4). For B> midpoint use ≤B(s0-4)+2(q+1)<=q(s0-2)+2. This also covers B=0 trivially.

Thus TOTAL actual bridge charge plus the possible extra wrap slacks is <=R[(m-1)(s0-2)+2], while base per-run rounding slack <=(m-1)(P+R-1). All actual runs cover labels exactly: as earlier if no greedy run constrained solely by remaining minima, last residual length >=Lmin, and subtracting previous budgets from sufficient total using this combined bound guarantees its actual cost. Therefore new uniform allowance for capacity H(C+F)<=2mE-B_m:
       B_m=mB0+(m-1)(P+R-1)+R[(m-1)(s0-2)+2].
It improves previous greedy undoubled-Bm by 2R(m-2), equal m=2. This is a valid exact OR with previous stronger/tighter special branches. Keep old individual min budgets and common reserve capacities, or accepted separate refinements; exact physical doubled bridge proof unchanged. No numerical global cutoff.