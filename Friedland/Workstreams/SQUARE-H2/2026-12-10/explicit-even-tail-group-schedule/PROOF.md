# Explicit even-tail group schedule (paper case D)

Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. This is a direct formalization of the large-width part of the retained even grouped proof, not a newly solved conjecture.

Put a=2(d+1), m=n+d, d>=3. For m>=4d^3+4d^2+4d+10, exact division gives r=(d+1)n+1: the numerator minus (a+2m-2)(d+1)n is 2(d+1)d^2, positive and at most the denominator.

For i=0,...,d, place k_i=n+1_{i=d} original points in block i, as p_i=i(d^2-1) pairs and k_i-2p_i singletons. The total is exactly r. The incoming carry is 2p_i, outgoing size and carry are both B_i=2p_{i+1} for i<d and zero for i=d. Since v=m^2-r=n(m-1)+d^2-1, the carry inequality 2v+2p_i<=k_i(2m-2)+B_i is equality before the final block. At the final block it follows from (d+1)(d^2-1)<=m-1.

Writing E=r-B_i-k_i and u=m-k_i, the paper threshold implies n>=2d(d^2-1)+4d+10, n>=(d+1)d^2, and n>=(d+2)^2. Hence 2p_i<=k_i, B_i<=m, 5<=k_i, 1<=u<=d, E>=2(m+d), and (u+2)^2-2<=E. Indeed 3n<=dn and k_i<=n+1, B_i<=2d(d^2-1). The closed structured gate with H=2, Gin=Gout=2 has cost <=2(k_i+2u)-3<=E. Its rank and gap hypotheses hold since k_i>=5 and u>=1.

EvenTailArithmetic formalizes the exact rank, counts, budget, and carry. EvenTailSchedule takes a dependent sum of actual block IDs, pair group indices and singleton indices, then uses genuine cardinal equivalences to compute own/out counts. The endpoint bounded_paper_tail applies EvenScheduleRealization.bounded_of_schedule to the actual tuple. It introduces no free local witness assumption, but the imported general local detector and the new script still need strict Lean verification.

This closes the source-level integration of one infinite region only; remaining even regimes A/B/C, small anchor certificates, odd-axis group assembly, and full H2 verification are not claimed complete. Existing width growth and other research remain unchanged.
