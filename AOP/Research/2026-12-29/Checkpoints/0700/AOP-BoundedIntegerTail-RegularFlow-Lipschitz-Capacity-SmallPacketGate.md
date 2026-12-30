# Bounded integer tail: direct all-tail-excluded regular Hall with Lipschitz capacity loss

30 December 2026. Exact actual integral reserve-flow sharpening for accepted bounded-h/E internal reserve proof. Consumes AOP-2-BoundedIntegerApproach-InternalReserveBulkClusters-And-ColoredTail-ActualFloor.md §§3–5, strengthened actual packed unsafe clusters and safe preflow sources. No change to physical rank formulas. Improves ordinary packet count and total capacity. No numeric B_a promotion.

## 1. Exact regular reserve allocation on ordinary packets

There are z low groups partitioned into packets between M0 and Mmax=2M0-1, N_tail tail donors in DISTINCT SMALL M0 packets. Exclude ALL these tail packets from REGULAR reserve flow; their forced non-dedicated special labels were already assigned into safe bulk clusters (one per packet per cluster, exact Tspec labels), dedicated tail packets empty. All q bulk clusters have h donors in distinct packets and E required reserve labels. A cluster may have preassigned special labels in tail packets (safe) or none. Thus remaining demands <=E each, total q E - Tspec = w-w_tail-Tspec. No additional preassignment in ordinary packets needed even for unsafe clusters; assigning all their regular labels outside all tail donor packets is exactly prior special requirement.

First choose w_tail actual tail-reserve labels one per DISTINCT ordinary packet, all nonprivate physical positions; possible if number of ordinary packets Pord>=w_tail. In every low group reserve capacity n-1 (one private root left unselected). After these one-per-packet tail reserves, every ordinary packet p has available capacity c_p with
       cmin=(n-1)M0-1 <= c_p <= Cmax=(n-1)Mmax.
Here cmin>=1 (n>=2,M0=ceil((n-1)/(d+1))+1>=2). Its available slots are jointly physical distinct labels. Every regular cluster→ordinary packet edge capacity1, forbidden only when its own donor is in that packet (at most h ordinary packets per cluster). No preassigned special label lies in ordinary pool so no other cluster-specific forbid. At most Mmax clusters forbidden at a packet because packet has at most Mmax low donor labels, each bulk donor belongs one cluster. Distinct clusters' requested rows remain distinct by capacity, each cluster no label within own donor packets and at most one per packet. All actual localization constraints met.

Ordinary total capacity after chosen tail reserve labels is
      sum_p c_p=(n-1)(z-M0 N_tail)-w_tail.
Thus exact necessary sufficient total-capacity inequality for this Hall proof is
      (n-1)(z-M0 N_tail) >= w-Tspec,
rather than prior >=w (the special tail labels already paid some demand).

## 2. Exact stronger bound for all subset Hall inequalities

Set Bstar=Mmax+Cmax. For any cluster subset S, k=|S|.
If k>=Bstar, every ordinary packet has at least k-Mmax>=Cmax allowed edges from S, enough to saturate its capacity c_p; hence available total capacity =sum c_p>=remaining total demand by above. 

For 1<=k<Bstar, let f_p be number of S clusters forbidden at p. Each member forbids at most h ordinary packets, so sum_p f_p<=k h. The capacity contribution at p from allowed distinct S edges is min(c_p,k-f_p). The elementary 1-Lipschitz bound
      min(c_p,k-f_p) >= min(c_p,k)-f_p
therefore gives available total capacity >= Pord min(cmin,k)-k h. Demand of subset <=k E. It suffices
       Pord >= ceil[(Bstar-1)(E+h)/cmin]
since cmin<=Bstar-1, and maximum of k/min(cmin,k) over k∈[1,Bstar-1] equals (Bstar-1)/cmin. All integer arithmetic, no strict buffer or imagined number of available packets. 

Thus the exact combined packet count condition is
       Pord>= max(w_tail, ceil[(Bstar-1)(E+h)/cmin]).
Together with total-capacity inequality above this proves every integral Hall demand inequality, hence actual regular reserve flow saturating all remaining cluster demands. Choose distinct nonprivate physical labels in each packet according to integer flow. ALL labels of clusters touching any tail donor packet now automatically outside every tail packet, as prior required; no separately greedy complete preallocation necessary. All safe forced special roots are already in distinct tail packets, and all cluster labels obey one per packet. Tail reserve rows in distinct ordinary packets generic nodes independent of bulk poles. Hence exactly prior coalescence and low packet rank conditions hold (no repeated cluster center inside any packet, no reserved row in own donor packet). The bounded high tail literal and moment ranks unchanged.

In bounded-h uniform scalar compiler retain Qreq from packed unsafe clusters and private-root preflow, replace Preq=Nmax+max(wtail_max,Bstar*(h+E)+1) by
       Preq=Nmax+max(wtail_max,ceil[(Bstar-1)(E+h)/cmin]).
For uniform lower width derived from regular total capacity, can retain old >=w because Tspec actual may vary; or use exact conservative Tspec minimum across w_tail remainder classes, NOT Tspec_max. In exact per-shape gate use >=w-Tspec. All h q+N_tail<=z signed floor, actual source dimensions and other prior finite gates retained. No numerical global B assertion.