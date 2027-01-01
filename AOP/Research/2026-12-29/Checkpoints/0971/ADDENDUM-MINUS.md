# Nearby D0−2: all-rank lower repair by reverse nested supports

Separate mathematical addendum candidate for independent audit. Use the same precise W,P,e,L0,a,d0,r0 and hypotheses as PLUS proof (e=S_B even >=8, P>=4e²). Now D dimension d=d0−2=2P−2e. True critical ratio
\[
 \frac{deP}{d+e+L0}=r0−\frac{e(e−1)}{P−1}
\]
has positive decrement <1, so true floor r=r0−1 and ceil r0. Upper r0 inherited from actual CP0953 perfect theorem: choose a surjective linear map old D→new D with every mark's D vector nonzero under the map (generic map/marks); each actual affine tangent projects onto corresponding actual new tangent. Old tangent span full ambient, therefore new full ambient. Only lower r needs proof.

## Reverse roster

Choose l=e−1 high rows with row occupancy e/2+1=a+2, all other normal rows occupancy e/2=a+1. One column beta_j=1, all other 0. Set C_j=d/2+1−beta_j=P−e+1−beta_j. Then total occupancy from rows de/2+l=r0−1 equals sum columns. Let alpha_i=1 high,0 normal. Raw columns R_i+C_j+(e−2)p_g as before, so occupied true surplus k_g=a+alpha_i−beta_j>0, empty true deficit q_g=a−alpha_i+beta_j>0. Row signed room =
\[
 e(a−alpha_i)+1−(e−2)R_i=\begin{cases}−(2e−3)&high,\\1&normal.\end{cases}
\]
Designate each high row a disjoint group of t=2e−3 normal rows. Fix set S of a+2 columns occupied in the high row. Each assigned normal row occupies exactly S minus one removed column j∈S. Across assigned normal rows choose removed-j multiplicities no larger than actual high source k_(high,j)=a+1−beta_j. Capacities sum at least a(a+2)>=4a+1=t. Same subset and greedy multiplicity template can be used for all groups. Grouped row count G=l(t+1)=2(e−1)². For grouped column occupancy G_j between0 and G, exact remaining M_j=C_j−G_j in [0,U], U=d−G, since P>=4e² implies G<=min C_j and <=d−max C_j, each at least P−e−1. Remaining requests sum U(a+1) from exact totals. Same cyclic construction fills the U other normal rows degree a+1. All source/target local ranks exact on actual generic core tuples as PLUS.

## First actual D stage, allowing a literal owner several destinations

For high row i and each assigned normal row i' missing column j, transfer one unit from occupied (i,j) to empty (i',j). Select incoming E-neighbor actual owner p at (i,k), any k∈S\{j}. For all targets missing SAME j from the high row, choose distinct such labels: allocated <=k_(high,j)=a+1−beta_j<=a+1=|S\{j}|. For targets missing different j the same physical owner may be selected, but then all destinations i' are DIFFERENT, so each physical rate (owner,destination D coordinate) genuinely distinct. An actual owner's D-vector moves by adding those separate coordinate components (same physical base tuple, no copies). This is precisely allowed in the general two-stage no-spill theorem, where independence is within source/target and distinct rates identify distinct physical moves.

At every other possible initial source cell of chosen rate, corresponding destination occupancy matches source occupancy because high support S and normal support S\{j} differ only at j. Both occupied => target Q=0; both empty => source K=0, including selected owner's own base column at k. Thus actual first derivative has exactly the designated source→target active block. Its selected coefficient row on K is independent with all first selected labels at that source by literal deletion, and target sees only one first label. All units F=l*t have actual full independent rank and residual K/Q localized per original cell. Each high row emits t, net residual room0; each assigned normal row receives1, net residual room0; every other normal row retains deficit1. Hence every D-row E-fiber has residual total K<=Q.

## E-stage and all-rank conclusion

Match all remaining actual K units within each D row to true residual target Q. Available actual private incoming labels from other D rows in same E column j count >=C_j−1>=P−e−1. Exclude all first moved physical IDs (at most F<2e²); by P>=4e² this still leaves >=a+1, maximal original source k. Choose literal distinct per source; each target's probes distinct across different source columns and globally different from first moved owner IDs. Source union first+second distinct and <=original k, target union distinct private and <=original q, as in PLUS. Thus actual first-control residual coefficient row restrictions/probes independent on common physical rank-open. E-control block-diagonal in D rows, share rate variables via nonempty open intersection. Actual η-Schur of Φ_D+ηΦ_E then actual physical τ-Schur consumes all original K. Therefore true lower r=r0−1 raw columns independent. Upper inherited, all ordinary ranks expected. No claim outside specified hypotheses; no new numerical rank witness or Lean validation. The PLUS and MINUS are separate proofs, not an unjustified sign-reversal of rank conditions.
