# Direct near-boundary owner-slot mixed rank: arbitrary number of owners

This is an actual mixed-rank theorem giving a simple owner seed class, not a generic relational assumption. It uses an independently proved projected directional packet rank and a nonempty actual base-tangent projection open.

Let W be a physical product with ambient dimension M, w=sum projective factor dimensions, C=w−1≥0. Let A,B have dimensions n,m≥1. Use K≥1 genuine own full points, α_B external B-direction fibers and α_A external A-direction fibers. Inclusive B-radial count is R=K+α_B, inclusive A count S=K+α_A. Suppose the total is a lower state of slack k≥0:
   R m+S n+K C=M n m−k.
Define H=(M−1)n−R, and assume
   H≥C,    m≥K,    k≥K(H−C).
Also assume the actual projected packet theorem is available for W,A,R in its literal gate: the projected quotient of R genuine independent W×A radial marks has exact maximum rank for arbitrary remaining B packet width and A-fiber count. In particular this holds for universal 1≤H≤n (every physical core M≥3), for the larger selected-capacity results, or for the established outside-coordinate density range. If H=0 is used, it needs the elementary all-but-one-coordinate radial case (C=0); we do not infer it for C>0. The exact gate matters.

Then the actual mixed columns are independent at their expected lower dimension, and in particular if k=0 the state is full. The perfect requirement in this theorem forces H=C (as K≥1), giving a near-boundary perfect owner seed for any number of owners.

## Proof

Choose R true pure W×A radial labels, distinguishing K as the own points' W,A labels. Their radial span L is independent generically. For each owner p, its actual base W×A cone tangent T_p has dimension n+w=n+C+1. The projection of pure W×A vectors spans (W⊗A)/T_p, since the standard pure coordinates span the whole ambient. Because
   R−1=(M−1)n−H−1 ≤ M n−(n+C+1)
by H≥C, all other R−1 radial labels can generically be chosen independent modulo that fixed tangent. Thus there is a nonempty actual rank-open in the full radial mark space on which L∩T_p is exactly the owner radial line, and dim L=R. Intersect these finitely many nonempty opens for all distinguished owners; the physical parameter space is irreducible. On this common open, each actual residual base tangent projected into Q=(W⊗A)/L has precisely n+C independent A and W directions (the radial direction is already in L). Note dim Q=n+H.

Choose the K owner B labels to be distinct coordinate basis vectors b_i of B, possible because m≥K. Their B-direction derivatives, together with all external B fibers, span exactly L⊗B, of dimension R m. Quotient it. The remaining owner A/W tangent directions live in the distinct slots Q⊗b_i; thus they are independent, total K(n+C). This does not assume arbitrary projected owner directions; their rank was proved in the actual base tangent projection step.

Choose complementary physical B' of dimension m−K. Put every external A-fiber label in W×B' (not in the owner B slots). Its projected span is in Q⊗B', disjoint from the owner residual tangents. The remaining exact expected count is
   α_A n=(n+H)(m−K)+K(H−C)−k ≤ (n+H)(m−K).
If m=K, the nonnegative count must be zero and there are no external A fibers. Otherwise the accepted projected packet theorem for these actual old radial parameters and m−K packet width gives a nonempty rank-open where all the α_A n projected A columns are independent. Its old radial parameters are the same free genuine W×A vectors; the K designated owner tangent opens and the packet rank-open intersect after pullback to the full old/new physical parameter space. No assumption of generic independent projected owner directions is made. Thus the projected total rank is K(n+C)+α_A n, and adding R m gives exactly M n m−k. Since this is a lower state, every expected column direction is independent. For k=0 the same computation gives full rank.

The transpose, exchanging A/B and inclusive counts, is identical. The statement does not prove owner states with H<C or H−C>k/K, nor overfull states, nor all parent perfect/nonperfect ranks. No numerical scan, Lean proof or priority claim.
