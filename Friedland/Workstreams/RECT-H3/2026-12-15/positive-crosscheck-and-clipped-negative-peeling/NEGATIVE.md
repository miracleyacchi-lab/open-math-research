# G35: concentrated short lists and clipped overfill in the canonical negative region

Target and notation: strict rectangular H3, 4<=a<=b<c<(a-1)(b-1), L=a+b-2, R=ceil(abc/(L+c)), E=ab-R, sigma=RL-cE, f(i)=i(L-i+1). Write s for the canonical index, t=s+1, and assume sL<E<f(t). Thus delta=f(t)-E>0, J=tL-E=t(t-1)+delta<L, W=s(s-1), H=J-W=2s+delta. Set L=qJ+rho, 0<rho<J, G=J-rho, q>=1. Put u=tc-R=(cJ-sigma)/L, v=c-u. This uses u low groups of s and v high groups of t actual rank-one owners. Each assigned high donates H first-order dimensions and retains its repeated-set W ordered second-order crosses as in G34/PEELED_TRANSFER.

**Theorem (sufficient conditions).** Suppose either 2<=s<=5 and a>=40, or s>=2 and a>=4s^2+40. Then H3 holds under either of these explicit gates:
- A: G<= (q+1)W and 3u<=2c.
- B: G>(q+1)W, Z=max(0,(q+1)u-c), P0=qW+rho, Z P0<=cW, and at least one of s=2, P0 even, 3Z<=2c.
G34 already handles rho=0 and (for s<=5,a>=40) G<=qW+2. Gate A extends the latter bound without requiring a fixed budget surplus, and gate B allows clipped overfilled receivers. These are additional sufficient conditions, not a universal negative theorem. Inclusion relative to other Gale/period-extension theorems is not audited.

## 1. Exact local budgets and donor counts

The integer round-up identity gives 0<=sigma<L+c and u>c(J-1)/L-1, u<=cJ/L<c. In both dimension ranges c/L>ab/(tL+1)-1>2.32, since ab>=aL/2. In particular u>J and q u<=c. Every chosen high is assigned to at most one low. For l assigned highs the signed ordinary demand is P=kappa_s-lH=L-(l+1)H. Since the first-order rows are retained even when this demand is negative, it suffices to use max(P,0) ordinary tests. For l=q-1 this is P0=qW+rho, and for l=q the signed value is P1=(q+1)W-G.

In gate A, put k=ceil(u rho/J), Z=u-k=floor(uG/J), assign k lows q highs and the remaining Z lows q-1 highs. The count k+u(q-1)=ceil(uL/J)-u<=v. Here both P0,P1 are nonnegative. Their sum over all receivers is <=u LW/J<=cW, since k>=u rho/J. All c owner groups have exactly one list of ordinary stars of half-weights 1,...,s-1, also those highs whose exception was assigned.

In gate B, assign k=min(u,c-qu) lows q highs and Z=u-k=max(0,(q+1)u-c) lows q-1 highs (the total assigned does not exceed v). The k signed demands are negative and we clip them to zero. The Z others have demand P0. By hypothesis the total is <=cW. Nothing is discarded from the first-order transfer on an overfilled low.

## 2. Gate A: short templates can share a bin

The G34 argument already applies verbatim whenever both signed demands are at least W-2, with the only required packing estimate 3u<=2c. For general s the same combinatorial proof works. It remains to treat qW+2<G<=(q+1)W, which requires s>=3.

If the number of odd demands is odd, round one up by one (the budget cW is even). Pair the remaining odd demands provisionally, B pairs (B<=floor(u/2)), subtract one test each and denote the resulting even directed demands by D. Reserve B short templates, consisting of one shared unit and the remaining entire list {2,...,s-1}; the latter has half-weight T=(W-2)/2. All other templates are full lists {1,...,s-1}. The total half-weight equals the sum of adjusted ordinary half-bins D/2 plus waste.

The Z large bins have D>=P0-1, so each holds at least K=floor((P0-1)/(W-2)) short lists. K>=1. Since u>J and G>=qW+3, Z>=G>=3. If G>=J/2 then Z>=floor(u/2)>=B. If G<J/2, then K>=(P0-W+2)/(W-2)>=rho/(W-2)>J/(2(W-2)). Consequently ZK>(uG-J)/(2(W-2))>u/2 (G-J/u>W+2). Thus ZK>=B. Place the B short lists in these bins, keeping each list whole. If B=1 choose a large bin not one of the two odd endpoints; if B>=2 place the first two lists in distinct large bins. Each template forbids at most one endpoint (its ordinary destination), and if B>=2 not all templates forbid the same endpoint. Assign two distinct endpoints to each template by Hall: a proper subset of templates collectively sees at least 2B-1 endpoints, enough for its at most 2(B-1) slots; the whole set sees all endpoints. This also verifies Hall for subsets of individual slots. Pairs need not be chosen in advance.

After this, allocate all full-template entries by decreasing half-weight into remaining ordinary bins and waste. With c-B>=u by 3u<=2c, for size z>=2 the not-yet-used smaller entries from full lists have half-weight >=(c-B)(z-1)>=u(z-1). With the current item z, the total free weight exceeds (u+1)(z-1); hence some bin accepts z. Units fit exactly. For s=2 the short lists are empty and only unit items remain. This proves the global combinatorial allocation, not separate local existence.

## 3. Gate B: overfilled lows need no ordinary bin

Only Z positive bins are active. If Z>=3 use the same parity rounding and bridge subtraction as above; P0>=W, so each adjusted even D>=W-2. Place each of the B<=floor(Z/2) short lists in a distinct large bin (if B=1, outside the endpoints), then match endpoints by Hall as before. If Z<=2 simply round all odd demands up and use no bridge; the total is <=2(L+1)<=cW by c/L>2.32 and W>=2. No negative demand is rounded up from zero. Every resulting bin is even. If P0 is even then B=0. Otherwise 3Z<=2c gives c-B>=Z. For s>=3 the same descending packing works with Z instead of u, and when s=2 it is unit-only and needs no such inequality. The waste bin is always nonnegative.

## 4. Actual labels and geometry

Both gates use an abstract list bijection exactly as in G34. Every ordinary target receives at most (L+1)/2 whole stars, hence at most that many distinct templates. A template serves at most s-1 ordinary receivers. Exclude their own labels and bridge partners (at most 2(s-1) actual low groups), and for short templates also forbid both shared endpoints and their assigned private highs (at most 2q+2). Conversely any actual group is forbidden by at most L+2 templates. We have c>L+2q+2s+2: q<=L/J, J>=s(s+1)+1>=7, and c>2.32L, while 2s+2<=12 for the first dimension range and 2s+2<=L/4 for the second. Hall gives a bijection of templates to actual groups: a subset of size <=c-2q-2s sees enough, and a larger subset sees every group. No self-routing, bridge donor overlapping the endpoints' ordinary assignment, or overlap with their private highs. The repeated set of an assigned high may serve its own low, permitted by the original peeling calculation.

All rows are the actual first-order exception transfer and second-order divided cross differences of PEELED_TRANSFER and G34, including the normalized shared unit of G34 section 7. In particular each short template's omitted unit has one common coefficient (sum of the two assigned endpoint factors); its separated tests come from the two orientations. Different stars are divided at their actual distinct hierarchical powers, with no extra independently prescribed rows. The ordinary graph avoids partner groups by the label exclusions. If the parity adjustment gives excess scalar tests, omit those in the row rank argument only.

We detail why clipping and larger s preserve the rank proof. At a low let l<=q, P=max(0,L-(l+1)H), C=2sl+P, D0=kappa_s-C. Then D0<=l delta since equality holds for nonnegative signed demand; also D0<=kappa_s<L. The G34 fixed-rectangle argument only uses those two inequalities (instead of equality when there is no overfill). The fixed cells include the 2sl exceptional crosses and P ordinary/bridge cells, not lH independent hypothetical tests. Their containing rectangle sizes are <=max(t,3) with sum of squares <=t^2 L/J+s^2(L+1)/2+9. For s<=5,a>=40 these satisfy the G34 rectangle condition. For a>=4s^2+40, L>=8s^2+78, A=a-s>=4s^2-s+40, B'=b-s>=0.45L; max(t,3)<=A/2 and t^2/J<1.3. Thus
  t^2 L/J+s^2(L+1)/2+9 < A B'.
This is the fixed NEGATIVE_TRANSFER independent-rectangle gate; the distinct selected cells are independent, including the padded 3-square for the shared-unit normalization as in G34. The fixed-label count is at most
  R-N <= s+l t+s(L+1)/2+4 <= (t/J+s/2)L+K0
where K0=12 in the first regime and K0=2s+10 otherwise. Before the exterior radial tests, the normalized F has dimension N+D0, by counting these independent cells. For fixed F the lift freedoms are at most N-delta; homogeneous freedom prescribed on two private highs is <=[N+E-f(2t)+1]_+, retaining the unscaled special radial in the one-high bound, exactly as in G34/PARITY_FREE_PEELING.

For s<=5 reuse G34 section 7 estimates; none uses D0=l delta except to conclude projective independent-incidence dimension <=-1. For the larger-a case, R>ab-tL gives N>ab-(t+t/J+s/2)L-K0. Since ab>=aL/2>=(2s^2+20)L and K0<=L, N>4L>=4a-6, N>=D0+2, N>delta, and R-1>L. Further 2t<=a and f(2t)-E=t(L-3t+1)+delta>L+3. These bounds ensure rank>=2, uniqueness of lift and nonproportionality, and the two-high freedom estimate, as in the cited proof. In the varying-ratio stratum for h participating lifts, 2<=h<=l, the required positive difference is
  Delta=N-D0+(h-2)delta-h(2(a-t)-1)-(b-2t)
       >(1-4/J)ab-(t+t/J+s/2+2)L-K0.
The inequality uses h<=L/J, L<=2b, b<=L. It is positive, since 1-4/J>=3/7, t+t/J+s/2+2<=1.5s+4, K0<=L and (3/7)(2s^2+20)>1.5s+5 for s>=2. Thus the fixed exterior incidence proof applies: independent evaluations give relative dimension <=D0-l delta-1<=-1; minimal dependent lists give constant-ratio bound -1 or varying-ratio bound -1-Delta; h=1 violates the rank-four quadratic test; l=0 has only the scalar exterior conditions and D0<=0. This checks every numerical condition of the same geometric proof, including the extra overfill rows. No assertion of arbitrary independent coefficients is needed.

All separated receiver rank minors persist at nonzero normalization parameter on the same actual label space. The finite intersection of dense opens is nonempty. The original tangent matrix has full rank, and the old total-degree <=2abc grid interpolation supplies the integer witness demanded by H3. QED subject to the explicitly fixed geometric lemmata G34/NEGATIVE_TRANSFER/PARITY_FREE_PEELING/PEELED_TRANSFER/VARIABLE_RATIOS/ADJACENT_TRANSFER. No Lean or independent external review.

## 5. Examples and limits

Gate A extends qW+2 strictly, e.g. (40,40,222), s=5, L=78,J=52,q=1,rho=26,G=26>22, W=20,u=148, sigma=0. Gate B includes (40,40,498), s=2,L=78,J=18,q=4,rho=6,G=12>10,W=2,u=110,Z=52,P0=14,52*14<=498*2. For higher s, (184,184,4696), s=6, gate A, and (184,184,4776), s=6, gate B. Other theorems may already cover these examples. No claim that all previous negative gaps are filled. In particular clipping may exceed the budget when sigma=0; the arbitrary primitive negative paths still need proofs.
