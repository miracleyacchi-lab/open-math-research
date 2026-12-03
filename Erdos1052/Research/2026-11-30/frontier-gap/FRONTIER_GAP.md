# Erdős 1052: reduced frontier denominators and weighted prefix gaps
2026-11-30. Original H2 remains open. Start ledger blob 546c837deb97fd84fcb934e98a893074afb6d161. Parent PR #42923 was read and its merged state and exact H2 checked. Manual phase8 commit 26c29e860ecabbe4c17f503d67c9d5a238317887 already establishes K25 (uniform tail) and K27 (unweighted prefix gap). This is a strengthening of those estimates, not a new proof of K25 or the conditional explicit forest bound. No official submission or lease operation.

## Reduced denominator (paper proof)
For any genuine ExactData(a,e,P) with positive a,e, let S be a descendant-closed subset of P, including the actual cutoff S=P∩[1,2^m]. Each ordinary prime divides at most one of all successors and with multiplicity one. Let C be the set of ordinary children of members of S, and let R=prod(S\C), u=sum_{p∈S}v2(p+1), v=sum_{p∈S}v5(p+1), B=2^u5^v. Cancellation gives F(S)=B/R exactly, in lowest terms since R is coprime to 10. The actual root set S\C may include boundary vertices supplied by parents outside S; it is not the set of global source roots. The budgets give u≤a and v≤e (indeed v≤e−v5(2^a+1)).

## Weighted gap (paper proof; algebraic Lean candidates)
Set d=2R−B>0. For z>0 an integer with T_z=2z/(z+1)>B/R, let G be a positive integer dividing B and d*z, so G≤B. The positive numerator N=d*z−B is a multiple of G and hence N≥G. The gap is N/[R(z+1)]. If d(z+1)≥4R then N=d(z+1)−2R≥d(z+1)/2, giving gap≥d/(2R)≥dG/(4R²). Otherwise N≥G and z+1<4R/d gives gap>dG/(4R²). Thus

    T_z−F(S) ≥ dG/(4R²).

For z=2^a use G=2^u. For z=5^e use G=5^v for empty S, and G=2*5^v for nonempty S: B and d are even then, so the required divisibility holds. The targets are strictly above F(P) because the other source correction is positive. With epsilon_m=[4(m+1)^2+8]/2^m (K25), we obtain

    d*2*5^v/(4R²) ≤ epsilon_m+2^(1−a)   (S nonempty),
    d*2^u/(4R²) ≤ epsilon_m+2/5^e.

The first uses T_{5^e}, the second T_{2^a}. Consequently when a≥m (respectively e≥m), the appropriate numerator times 2^m is ≤4R²[4(m+1)^2+10]. This is a necessary frontier mass inequality without bounds on leaves or exceptions. The old K27 bound 1/(4D²), D=prod S, is weakened by retaining canceled vertices and ignoring the divisibility; the new inequality dominates it. It does not bound R or d/G uniformly. If both a,e≥m, there is also d/R≤epsilon_m+4/2^m, by 2−F(P)≤2(2^(−a)+5^(−e)).

## Two-source transfer refinement (paper proof)
Use the existing exact transfer identities T=5^X/2^Y=(1+2^(−a))F(D2), 2/T=(1+5^(−e))F(D5), where X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). Let S_i=D_i∩[1,2^m] and write its reduced data B_i,R_i,u_i,v_i. Since X≥v_2 (the prefix sum in D2) and Y≥u_5, and since both differences are positive, exact integer divisibility gives

    5^(v_2)/(2^Y R_2) ≤ T−F(S_2) ≤ epsilon_m+2^(1−a),
    2^(u_5)/(5^X R_5) ≤ 2/T−F(S_5) ≤ epsilon_m+2/5^e.

For example the binary numerator after multiplying by 2^Y R_2 is 5^(v_2)*(5^(X−v_2)R_2−2^(Y+u_2)), with the parenthesis a positive integer. The analogous five numerator has factor 2^(u_5). Component tails are at most the global tail. With L2≤L0, the chain partition gives reciprocal tail≤2L0/2^m and F(D2)−F(S2)≤4L0/2^m (use 1−prod(1+1/p)^−1 ≤ sum 1/p and F(D2)<2). Thus a≥m implies

    2^m ≤ (4L0+2)2^Y R_2/5^(v_2).

In a fixed-e family, Y is fixed since D5 is the unique full successor closure of the source; hence if the actual binary prefix contains no vertex in (H,2^m], R_2≤H^L0 and 2^m≤(4L0+2)2^Y H^L0. This excludes sufficiently wide empty intervals in that conditional regime, not multiple infinite rays or unbounded leaves. The source identities and chain-tail mechanism are earlier work; the weighted reduced-denominator formulation is the improvement here. We do not claim literature novelty.

## Exact execution
Run `python frontier_gap.py replay_fermat_20261130.zip`. 53,593 abstract positive-gap rational cases; 11 actual-balance prefix controls from (a,e)=(18,4); 22 actual source-transfer prefix controls. Exact integer trial division and Fraction arithmetic check all 70 conditional candidate sets (68-base and 69 one-prime extensions). Two identical output runs. The (18,4) control is outside H2; candidate sets are not actual solutions. For the base, R has 138 digits instead of D's 270; root count 27 (includes source 3, hence differs from 26 open-owner frontier), u=288,v=73; odd-e necessary lower bounds A=290,E=79. Ratios of lower gap bounds vs old 1/(4D²) have 446 (five target) and 481 (two target) digits. Across 69 extensions the ratios have 455–464 and 493–500 digits. The gap bound is still tiny and much weaker than the actual deficit of these prefixes. Uniform K25 alone forces next prime ≤2^40 for the base and ≤2^40–2^43 for extensions (cutoffs 1099511627776–8796093022208); the earlier tailored majorant is stronger, so no extra exclusion. No 69→smaller claim. The exact result.json is produced by the script.

Lean candidate `Erdos1052FrontierGap.lean`: three algebra lemmas, no sorry/admit/axiom declaration. No Lean/lake or pinned environment found here, so not kernel checked and no axiom audit; do not add to 246. The forest cancellation/valuation bridge and source refinement remain paper proofs, not covered by the candidate. Next: connect the new reduced-denominator mass constraint to actual source-root/extra-child occupancy or bound the number of escaping frontier roots; neither is achieved here.
