# Split double packets at width four: the unique singleton case

Base snapshot: fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9, RECT-H3. Grade M (paper argument).

**Theorem.** In the strict H3 range with c>L, suppose 4R=(2a−1)c. Then the actual critical tangent span is full and the official integer-grid H3 conclusion holds, without any further congruence, surplus, lower-width or rank assumption. Use the archived four-row result for a=4. The proof below handles every a≥5. This does not settle other denominators or every numerator at denominator four.

## 1. Parameters

Put d=a−1≥4, T=2d+1, q=c/4 (integral since T odd), s=TL−4E. Criticality gives 0≤s<4+L/q<8. Assign T actual centres per four-dimensional third block by consecutive runs on the cyclic list of a axes, as in G59-R. Each block has d double axes and a single axis S. In each block write D for its d doubles. Global loads M_h are floor/ceil(R/a), and K_h=b−M_h are K or K+1, K=floor(E/a). Since c>L, R>ab/2 and M_h≥K.

From ab=R+E=T(c+L)/4−s/4 and c≥L+1 one gets
b≥T(d−1)+(T−s)/2≥2d²−4. Hence
E/a≥[(2d+1)(2d²+d−5)−7]/(4d+4)≥d²−3,
so K≥d²−3≥13. Conversely TL=4E+s gives
b−K < (1+2/T)(K+1)−(d−1)+7/T ≤ 11K/9−1.

Use the actual G58-R §1 normalization, with V_g of dimension K_g the middle quotient by the M_g owner vectors, and third quotient by its own marks (one at S, two at g in D). Ordinary rows come once per other centre. Anchor each double h at its successor in a cycle of the doubles, as in G60-R §2: choose its two centre velocities to be distinct multiples of that target axis. At every double receiver its two anchor ordinary rows and two internal differences fill two complete lanes, where a lane means a line of the middle quotient tensored with the entire third quotient. A singleton centre has velocity zero. Each external label is given velocity epsilon^(-1) times a unit target vector, or a sum of TWO target vectors as specified below. Rescaling just those external differences by epsilon and taking the limit gives one row per source mark, with the same middle vector in both targets if split. No mark is routed independently.

## 2. Integers and allocation

Let n=K_S, e=n mod 2, and r=M_S−1−s−d. Discard s singleton external rows and use one remaining singleton external label at each double receiver; there are r others. We have r≥K−8−d≥1. At each double g there remain T−4 ordinary rows after anchoring. Together with the one designated singleton external label this makes 2(d−1) rows to occupy d−1 lanes. Let w_g=K_g−d−1 be the further lanes. Balance r into d counts r_g differing by at most one. In r_g lanes use one more singleton external label apiece and a half of a split double packet; in w_g−r_g lanes use an entire external double packet. Indeed
ceil(r/d) ≤ 11K/36−1/2 ≤ K−d−1
by r≤11K/9−2−d and K≥d²−3.

At S, if e=1 assign a split half to one lane containing both ordinary rows of a double j. There remain o=2d−2e ordinary rows, each to receive an entire packet from a different donor than the row's source. There remain 2m=n−2d+e lanes, grouped into m pairs, each pair to receive three full packets from three distinct sources. The total number of full packets assigned to S is o+3m. This exactly fills its 3n coordinates counting the e half. Counting all rows after the s discards shows r+e is even: more explicitly
2 sum_{h in D}(M_h−2) = 2(o+3m)+2 sum_{g in D}(w_g−r_g)+r+e,
by TL−4E=s. Thus r+e half slots can be paired across distinct targets: the largest multiplicity is at most (r+e)/2 by balance and d≥4 (for r=1 one has e=1). Pair opposite positions in a list grouped by target.

If e=1 choose j different from the double target paired with S. Assign each of the o ordinary rows its accompanying full packet from the next double in cyclic order; assign the 3m remaining full packets at S by reading consecutive triples cyclically. Each donor h has residual supply U_h of external packets at least
b−K−1−2−2−ceil(3m/d)
≥ K−6−3(K+2−2d)/(2d) ≥ (5K−30)/8 >0.
Here the first two subtractions of 2 account for centre labels and the packets accompanying ordinary rows respectively.

Every remaining full slot at g forbids donor g. Each pair of half slots forbids its two double targets, or its one double target and j if paired with S. Residual supplies and these slots balance by the identity above. For a set of donors of size ≥3 no slot forbids them all. For a singleton at most max w_g+1≤K−d+1 slots are forbidden; the other donors' supply is at least 3(5K−30)/8≥K−d+1. For a pair at most ceil(r/d)+1≤11K/36+1/2 slots are forbidden; the remaining supply is at least 2(5K−30)/8, which suffices. Hall's theorem applied to donor copies gives the required allocation. In particular all slots are actual external labels without duplication.

## 3. Proof of simultaneous rank for the split rows

Choose generic third marks in the block. Write H_h for the plane spanned by the two marks of a double and z for the singleton mark. At S a whole packet paired with a different source ordinary row fills a lane. For the three packets in a pair of lanes choose projected middle vectors u, v, u+v with u,v independent. Their third planes modulo z have zero triple intersection generically, so these six rows span the two lanes. The exceptional half at S, if present, is tested modulo z and H_j. At a double g every whole packet fills a lane, while each split lane has an accompanying singleton mark, so its half is tested modulo H_g and z.

There is a shared-label issue: the two halves of a packet cannot be specialized independently. Here is a simultaneous argument. Use an auxiliary variable W_S, an M_S-plane of the middle space, and choose the singleton owner vectors freely in W_S. Require them to span only at the end. Choose the double vectors, W_S and the singleton centre generically, postponing all singleton external vectors. The following are simultaneous nonempty open conditions:

* At S the indicated full-packet groups have the stated rank; if e=1 the ordinary pair has rank two in the remaining three dimensions and the residual functional on the split source plane is independent of the paired double target's functional. For this open alone use the lane specialization above and put the two ordinary vectors from j and the split vector on the last lane. The two functionals on the split source H_h then have kernels cut out by span(z,H_j) and span(z,H_g), with h,j,g distinct. They are independent generically: modulo z two distinct generic planes cut distinct lines on a third generic plane. This argument certifies nonemptiness of the rank-open condition, not dependence on that specialization at other receivers.
* At each double g, the two anchor vectors and the w_g whole or half packet middle vectors are independent in V_g. Modulo those dually reserved lanes, the T−4 ordinary rows and one freely chosen singleton row can fill the remaining d−1 lanes. To see nonemptiness for g alone, all relevant middle vectors outside g are distinct raw labels. Choose the anchor and packet vectors as coordinate directions, and pair up the ordinary marks and the extra singleton mark in the remaining lanes, with different marks per pair (the singleton occurs twice, all others once). The singleton centre belongs to W_S, which can be chosen to contain this centre; this last rank condition with a freely chosen additional row is the nonvanishing of some coefficient in its free vector. No external singleton label is used for more than one receiver.
* At each g, W_S maps onto V_g modulo the two anchor vectors. This is a nonempty open condition since M_S≥K≥K_g−1 and the target has dimension K_g−2. It does not require simultaneous arbitrary projections of one vector to two receivers.

The parameter space for these opens is irreducible (the tautological bundle for the singleton centre over a Grassmannian, times free vectors). Conditions can be tested separately even if their test specializations do not satisfy the other opens. Now choose each designated singleton external vector in W_S so its image modulo the two anchor lanes fills the assigned role: align the r_g extra vectors with the actual split lines at g, and use the other one for the ordinary complement. The displayed surjectivity permits all these choices, with one target per vector. At every g the unused quotient after full and anchor packets, singleton rows and ordinary rows is precisely one scalar per split line: the ordinary rows plus the one extra singleton are independent after forgetting the split lanes, so cannot impose any further relation inside them. The functional on each split H_h is exactly reduction modulo span(z,H_g), irrespective of the chosen bases in the complementary lanes. For split pairs between two doubles the two scalars are independent by the same three-plane argument; for a pair meeting S this was imposed by the first open. Consequently each genuine two-row packet fills both its remaining scalar coordinates simultaneously. This proves full rank in the auxiliary space.

Full rank is open in all owner vectors including the previously postponed singleton vectors. Intersect it with the nonempty open that they actually span W_S, so that the auxiliary quotient is the genuine one. Lift the epsilon limit and intersect the resulting nonempty block rank opens over the common raw parameter space exactly as in G58-R §1 and G60-R §2; then lift the radial limit. This produces a full abc minor of the original tangent matrix. It has degree at most 2abc; successive univariate interpolation gives a witness in {0,...,2abc} as required.

Dependencies at the base pin: 2026-12-15/homogeneous-width-extension-all-critical-budgets/PROOF.md §1, single-centre-cyclic-flow-all-small-numerators/PROOF.md §§1–2, anchored-double-centre-three-width/PROOF.md §2, and the four-row conclusion recorded in omitted-label-and-gale-displacement/LEDGER.md. No G66 local diagnostic rows are used.
