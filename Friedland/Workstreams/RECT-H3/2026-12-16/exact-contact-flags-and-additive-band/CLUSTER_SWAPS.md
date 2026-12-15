# Completing the cluster interpolation interval by swapping full edges

**M.** This supplements the growing interval argument of G67. Let w≥3, 2≤s≤w+1, A=(w+1)s, D=A−w, κ₀=(B+w−2)/(w+1), M₀=wκ₀−w+2 and J=(w+1)M₀. Strengthen the numerical width condition to κ₀>4w²D. Then **all** the offsets

    E = s(B+w−2)+j,   0≤j≤s,

give the literal bounded-grid H3 conclusion for every long third dimension attaining this E. Each E occurs; no condition on the residue of B is imposed. Only j=s−1 and j=s need a proof in addition to the earlier interval argument. The single-active-cluster case j=s−1 needs a different incidence pattern, not an extra assumed flow edge.

## Common arithmetic

Use κ=κ₀+j/A, δ=w−2+j/s, and as before let
    α=floor(j(w+1)/s)+1,
    C_j=wL−(w−2)(w+1)−α.
Indeed δ(D−j/s)/κ is positive and less than 1/s, so this is floor(RL/E) for R=AB−E. The inequalities showing the prescribed critical E and strictness at C_j in the preceding argument still hold: α≤w+2, and (w+1)(D−w+2−j/s)>α since D≥w+2. The offset (w+1)κ₀−(s−1)D+j is positive, and f(s)−E=s(D−s+1)−j>0. Smaller C at the same critical rank require no greater demands.

There are s−j clusters of type 0 and j of type 1. Each has w+1 members, sum of quotient dimensions B+w−2+t for type t, sum of labels J−t. Take K_g within two units of κ₀ as specified below, M_g=B−K_g. Before any swaps all full sets are the other w members of the cluster, so d_h=1−t and the raw partial count at C_j is

    x_g=(w−α+t)κ₀+e_g,
    e_g=(K_g−κ₀)(wD−α+t)+(D−1)(w−2)+j−t.

Uniformly |e_g|<3wD as D≥w+2, j≤w+1. When j=s, choose balanced quotient sizes inside each cluster. Here α=w+2, t=1 and every x_g<0. No transfer is needed.

## One active cluster

Suppose j=s−1. There is one type 0 cluster P and s−1 type 1 clusters. Choose K_g balanced in P. In every type 1 cluster copy this multiset and increment by one a member of a most numerous type. The resulting values lie within two of κ₀. This choice, which need not be balanced, makes type-matched edge exchanges possible.

The total positive demand is at most J. Indeed if α≤w then the nonnegative leading coefficients yield the upper bound

    (w+1)[(s(w−α)+j)κ₀+3swD] ≤ (w+1)[(w−1)κ₀+3swD] ≤ J,

because sα−(w+1)j≥1 and α≤w implies s≤w, giving 3swD+(w−2)<4w²D. For α=w+1 all leading coefficients are nonpositive and the upper bound (w+1)3swD<J follows from 3swD<wκ₀−w+2. Always α≥3. Each type 0 demand is ≤(w−3)κ₀+3wD, and each type 1 demand ≤(w−2)κ₀+3wD<(w−1)κ₀.

Choose one inactive cluster Q. We will exchange w+1 full edges of P with w+1 full edges of Q, preserving **both endpoint types**. Select a directed Hamilton cycle of P. Pair its edges h→g injectively with distinct internal edges h'→g' of Q such that K_h=K_{h'} and K_g=K_{g'}, with no g' receiving more than two chosen edges. This pairing is possible as follows. Let n≥m be the two type counts in P (m=0 allowed); n+m=w+1. In Q use only the n−1 and m unchanged members. If m=0 use a cycle on n−1 vertices plus any other distinct nondiagonal edge; n≥4. If n=m=2 choose the alternating cycle in P and all four cross edges between the one unchanged majority member and the two others in Q. Otherwise n≥3 and m≥1. Put the types in consecutive runs in the P cycle, obtaining n−1 majority-majority edges, m−1 minority-minority edges and one cross edge each way. Use a cycle on n−1 unchanged majority members and a directed path on m unchanged minority members, plus one edge each way between the types. This meets all stated counts.

Exchange each pair h→g and h'→g' for h→g' and h'→g. No diagonal or duplicate is created: each h and g in P occurs exactly once in its role and all replacements cross the two clusters. Every source full cost is unchanged because the two target dimensions match. Every target's removed third count is unchanged because the two source label counts match. Thus d and x are still as computed. Each g in P now has an available partial source h in P, namely its deleted predecessor. Give it exactly its positive demand from this h. The h has at least

    wκ₀−w+1−((w−3)κ₀+3wD) > 2κ₀

unused labels. Every inactive target can use all P sources except at most two by the pairing. Every P source is forbidden to at most one inactive target. Hence the cut of one inactive target has capacity >2(w−1)κ₀ and suffices; any two distinct inactive targets together see every P source, so the total cut proved above suffices. Integer flow supplies all these rows. The remaining directions, if any, are waste.

All relevant source sizes are larger than A+1 and exceed all receiver dimensions by at least one. Single-destination d=1 donors use the G49A/G51 tests. Every true split has a repeated color by the pigeonhole principle and thus satisfies G67-V/S after ordering. All partial destinations were made disjoint from the source's actual full sets. This proves full genuine tangent span and the integer-grid conclusion. The method does not assert arbitrary placement of d≥2 derivatives or unrestricted rectangular H3.
