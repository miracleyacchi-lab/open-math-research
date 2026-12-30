# Bounded integer approach: exclude all tail packets from regular reserve flow (candidate sharpening)

This is a simple stronger finite-gate version of §4 of accepted AOP-2-BoundedIntegerApproach-InternalReserveBulkClusters-And-ColoredTail-ActualFloor.md. It keeps exact physical reserve labels, same donor clustering and actual moment localization, but avoids preassigning E labels separately for every bulk cluster meeting a tail packet and hence the massive PRE/S0 multiplication in previous explicit threshold. Can be combined with new actual multiple literal colors AOP-2-BoundedInteger-Tail-MultipleLiteralColors-DFReduced-ExactHall.md if audited; also valid with original hF dedicated and T0≥max(E,F). Independent review requested.

## 1. Exact finite capacity gate

Use parent notation z low groups partitioned into packets of size M∈[L0+1,Mmax] (L0=ceil((n−1)/(d+1))≥1, Mmax=2(L0+1)−1). Let p_count actual total packet count, N_tail total tail donors, one in each distinct packet, D_ded dedicated tail count. Let q bulk clusters each of h donors, pq not a new variable; exactly hq bulk donors plus N_tail≤z. Every cluster needs E shared reserve physical labels, tail outside reserves count w_tail, total reserve demand w=qE+w_tail. Choose bulk clusters by parent's cyclic distribution of donor list by packets, require q≥Mmax (so no packet contains two donors of same cluster), exact h donors per cluster. Number of bulk clusters meeting ANY tail packet ≤Mmax N_tail. 
Put
   T_spec=(n−1)(N_tail−D_ded),
   Cmax=(n−1)Mmax, B0=Mmax+Cmax,
   p_ord=p_count−N_tail.
Sufficient finite gates:
   q≥max(Mmax, Mmax N_tail+T_spec),
   p_ord≥max(w_tail, B0(h+E)+1),
   (n−1)(z−Mmax N_tail)≥w.
Also p_count≥N_tail, automatic second. These replace the much larger q≥PRE+MmaxNT+... and p_count−... dense Hall threshold from previous conservative preassignment. Packet count may be lower bounded floor(z/Mmax) exactly, giving simple explicit affine-width checks. All roots/capacity restrictions at most n−1 reserve labels per low donor remain.

## 2. Physical preassignments and exact remaining Hall

Choose exactly w_tail actual tail reserve rows, one per distinct ordinary packet (packet not containing any tail donor), p_ord≥w_tail. Select one private root per low donor in all packets first, so each used packet has available nonprivate label positions (n−1)|packet|≥2. Tail reserve uses one per packet.

For each NON-dedicated tail donor, its own n−1 nonprivate labels must be reserve rows. Assign all these T_spec labels to DISTINCT bulk clusters chosen from the clusters that meet NO tail packet. There are at least q−Mmax N_tail≥T_spec. Thus each such special reserve label assigned to a cluster not containing any donor in its own packet, and at most one label per cluster (E≥1). All mandatory labels distinct from tail reserve labels. Dedicated packets have no reserve rows. These are precisely parent's required f_j=1/(t−p_j) and dedicated N_j=1 conditions.

NOW exclude EVERY tail packet entirely from the REGULAR bulk reserve flow, not just dedicated packets and cluster-dependent forbidden cases. The only reserve rows in ANY tail packet are the above special mandatory rows. This is legal because the reserve capacity threshold pays loss of at most Mmax N_tail low groups. In remaining ordinary packets available nonprivate capacity after tail reserve choices is
  at least (n−1)(z−Mmax N_tail)−w_tail ≥ qE.
This exceeds (or equals) true remaining bulk demands qE−T_spec. Each ordinary packet still has at least one available label (at least2 nonprivate slots originally, at most1 tail reserve used), and at most Cmax. A cluster needs E or E−1 regular rows (depending whether one special preassigned), each in a different ordinary packet, forbidding any packet containing a donor of that cluster. Special preassigned labels lie in tail packets outside flow so no additional forbidden ordinary edge. This ensures every bulk cluster touching a tail packet has ALL its reserve rows in ordinary packets (it cannot have a special label because special assigned only non-touch clusters). Tail packet local low+bulk rank witness of parent therefore works without separate E-row preallocation plan.

The remaining bulk cluster↔ordinary packet graph has unit edge capacity, left demand ≤E, right capacity ≤Cmax. At any ordinary packet, number of forbidden clusters ≤number bulk donors there≤Mmax (one per distinct cluster). For subset S of left clusters:
- |S|≥B0=Mmax+Cmax: each packet has at least Cmax eligible distinct clusters of S, so its full capacity accessible. Sum right capacities≥total demand≥S demand.
- 1≤|S|<B0: each cluster forbids at most h ordinary packets (physical donor locations). Hence at most h|S| ordinary packets are forbidden by any member. More than p_ord−h B0≥B0 E+1 packets are fully eligible to S; each has ≥1 available capacity and |S|≥1 unit edge, so accessible capacity ≥B0 E≥S demand. 
Thus integral capacitated Hall for all subsets, exact feasible regular assignment. No need enumerate clusters/width rank matrices. Choose actual distinct available nonprivate label slots in each packet as flowed. At most one label per packet per cluster, packet not containing any donor in cluster. For non-touch clusters special label lies in one excluded tail packet, and all other reserve rows satisfy same distinctness. All internal packet root coalescence, private high collision, Q support, physical row rank and actual local open arguments from parent are LITERALLY unchanged.

This removes old bounded special allocation term Mmax N_tail E from the packet conflict bounds, because it is unnecessary to choose regular rows for tail-touch clusters before ordinary Hall; forbidding all tail packets achieves that property globally. It also removes all extra PRE terms from per-packet forbidden count. Strict total capacity original slope n/A<n−1 ensures last inequality eventually. The new finite gate can be computed at exact h,E,N_tail,q rather than worst-case constants: q lower increases linearly w/E, p_count≥floor(z/Mmax), capacity linear in z,w. Substituting actual multiple literal quota improvement (if audited) reduces both N_tail and T_spec further. No new b/c asymptotic assumption from flow, no numerical overall cutoff claimed.
