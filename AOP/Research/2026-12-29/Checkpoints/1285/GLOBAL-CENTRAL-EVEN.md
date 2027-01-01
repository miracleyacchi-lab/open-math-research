# Broad central higher-order critical rank under EVEN population / split-width gates

2027-01-01. Actual tensor rank theorem using LOCAL/PAIRS/EVEN-BLOCK-PARITY, MANY-DONORS, CROSS-HOM plus WIDE-CROSS-HOM. Unlike isolated rays or same-sign Farey tests, partitions arbitrary moderate mixed critical populations into FOUR near-balanced packets, repairs all opposite residuals by true pairwise cross Hom. Explicit parity, subblock and endpoint gates remain; no claim full arbitrary widths.

## Statement

Fix r>=7 and an even integer s with (r+2)/4<s<(r+2)/2. Consider ANY sequence of positive integer physical vector dimensions
  A_1,...,A_r, C, D
all divided by n tending to1 as n tends to infinity. Require C even, A1 divisible 2s. Put M=prod A_l, S=sum_l A_l+C+D-(r+1), W=S-C, L=C/2. Let R be EITHER literal floor or literal ceil of MCD/S, separately for each format. Define t0=floor(R/L), t=t0+1 (if R/L exact this still defines t but no donors; below moderate gate excludes that), Q0=R-L t0, P0=L-Q0. Require:
  t EVEN, P0 EVEN,
  Q0,P0 >= epsilon L for fixed epsilon>0 (both populations moderate).
Then for all sufficiently large n satisfying these conditions, actual tangent rank at this critical R equals min(MCD,RS). No assumption on fraction R/L beyond literal moderate gate, no rational ray/same-sign Farey approximation or regular t divisibility. If BOTH adjacent critical ranks satisfy gates (or separately proven), every ordinary rank expected by subset/append. Perfect rank allowed if gates satisfied.

## 1. Exact populations, room and parity

Ideal R*=MCD/S; since R is floor/ceil, global signed surplus sigma=RS-MCD has |sigma|<S (or0 perfect). At binary-slab split donor room kappa=tW+2R-2MD; recipient delta=2MD-(t-1)W-2R, sum W. Sum Q0 kappa-P0 delta=sigma by literal total columns. Hence
  delta=(Q0 W-sigma)/L, kappa=(P0 W+sigma)/L,
both positive and of order n uniformly for moderate populations: W/n tends r+1, L/n tends1/2, |sigma|/L=O(1). In particular bounded positive multiples of n. t even => kappa even. Choose g=1 if delta odd, else g=2 (g bounded), V=D-g. A1 even implies W congruent nu+D mod2 for nu=sum_(l>=2)(A_l-1); delta congruent W, so V congruent nu. Actual parity vertical condition across every physical Xblock. Near-central t/M tends 2/(r+2), all LOCAL and PAIRS strict margins uniformly valid for large n by EVEN-BLOCK-PARITY. Every e_i positive, fixed exterior actual active labels at <=1/block fit. Exact arbitrary even t block owner grid via paired first-block coarsening, planned receiver same minus one cell, source/receiver own X marks independent in frames. No requirement t divisible by anything else.

## 2. Four exact packets of bounded size, no same-sign condition

Split integer Q0 into four Q_i differing at most1 (floor/ceil Q0/4). Split integer P0/2 into four nonnegative integers differing at most1, double to P_i even. Thus sum Q_i=Q0, sum P_i=P0, deviations |Q_i-Q0/4|<1, |P_i-P0/4|<2. All positive for sufficiently large n under moderate gate. Choose actual disjoint physical donor/recipient slabs accordingly. 

Each packet signed surplus sigma_i=Q_i kappa-P_i delta; sum=sigma. Exact bound
   |sigma_i| <= |sigma|/4 + kappa + 2 delta < S/4+2W = O_r(n).
Since P_i>=epsilon L/4-2, P_i grows at least a fixed positive multiple of n. Thus for every underfull packet alpha_i=-sigma_i>0, ratio alpha_i/P_i bounded by constant depending only r,epsilon; all residues even (Q_i kappa and P_i delta even). Choose FIXED integer w large enough that alpha_i<=2w P_i for all large n (e.g. using above uniform bounds). beta_i=sigma_i>0 even and O_r(n). For large n, delta>=g+2w automatically. Distribute target alpha even into alpha_u even<=2w per recipient, explicit greedy. No need small individual residue relative to line width, WIDE-CROSS-HOM uses multiple true reserve rows and free pure merging.

## 3. True local packet and pairwise rank gates all satisfied eventually

Each packet separately: MANY-DONORS covers its own sign, even t,P_i, g parity, delta>=g, regardless ratio. For every ordered under/over packet pair use WIDE-CROSS-HOM with this w and alpha_u allocation, actual internal counts and reserve beta modes. Need exact physical capacities and exterior budget, verified by uniform growth below. All actual rank outputs conditional only on these now-satisfied gates.

### Active owner and port placement

The block grid has J=A1/s=Theta(n), other r-1 physical axes widths Theta(n). Each first-axis block fiber owner count even and equal floor/ceil of pJ/2 doubled with p=s t/M tending 2s/(r+2)>0. Thus every first line has Theta(n) owner cells and permits, for sufficiently large n, a distinct port pair + all g distinguished bins (<=4g+2 cells), a normal size4 bin, or paired reserve size (2w+1) bins (4w+2 cells), with owner cells choice union of regular pairs. Number available distinct first-axis lines is product other widths Theta(n^(r-1)), r>=7.

Any local packet or two selected packets have total donors+receivers O(n). Internal mode total O(n^2) (each donor kappa=O(n)), hence total normal bins O(n^2). Ports O(n), active reserve bins beta=O(n) of constant size2w+1. Allocate DISTINCT first lines to all port pairs, individual normal bins, and each pair of odd reserve bins of one donor in same col. Number O(n^2) << n^(r-1), choose physical cells disjoint globally across all selected donors and cols. First-axis fiber capacity uniform as above. Every donor active-owner count <=2 kappa+(2w+1)kappa=O(n) << t=Theta(n^r) (can use sharper but unnecessary). Port cells disjoint active. w bridge groups use distinct physical Xblocks (J grows), frame dimension s>=4 enough for added bridge basis column independent of at most2 other designated owner/plan vectors. All special quotient groups literal first-axis or true Hamming pure bridge tree differences. Each foreign active label occurs at at most1 BLOCK cell in vertical sparse witnesses, so actual exterior U radial fits independent X direction by positive e. No whole-grid joint independence demand.

### Exterior budget and exact vertical counts

Any selected ordered pair of packets has at most Q0/2+2 donors and P0/2+4 recipients, so outside pair original ordinary label count at least
  R-(Q0/2+2)t-(P0/2+4)(t-1) >= R/2-6t.
R=L*t-P0, L=Theta(n), t=Theta(M), so outside >=constant n M > g M for sufficiently large n (g<=2). Each actual donor/recipient sparse witness special fixed+fill labels total <=g M: in each special col F_s=M-M_s and E_s=M_s-(literal projected groups rank count), nonnegative integer from actual basis construction, hence F_s+E_s<=M. Thus strong budget using original exterior labels OUTSIDE both packets satisfied, no invented radial points. Single packet budget easier. Required literal free vertical exterior count is R - selected own t_i - O(g M), of order nM with positive leading (R~nM), while all globally fixed foreign active radial labels O(n^2); capacity and enough slots as above. Exact raw square/surplus/deficit identities determine counts and parity; local vertical theorem covers them by actual square/subset/append. No coordinate degree overload at central r due s chosen. 

These are rigorous uniform eventual inequalities, no enumeration of tensor sizes. Given quantitative near-equal width tolerance, epsilon,r,s and n growth, each O comparison translates explicit constant bound from formulas; no common threshold claimed independent of convergence rate. 

## 4. Actual mixed repair and global tangent rank

For each packet individually, actual internal derivative has full expected injection/surjection on intrinsic nonempty rank open in unrestricted actual common core marks and internal physical tilt arrays, donors full and receiver raw independent (vertical and fixed shared pure marks handled in sparse proof). For each oriented under/over pair, WIDE-CROSS-HOM constructs actual sparse common-frame witness for FULL Hom from its internal reserve kernel dim beta into under packet residual coker dim alpha. Its actual intrinsic nonzero rank minor is open in unrestricted actual marks and internal tilt arrays; proof uses pair exterior label budget above, not simultaneous constrained charts across all packets. Finite intersection with all packet internal and local rank opens nonempty in irreducible physical product. Thus at final common actual data each packet internal T_i true, and each cross-control array spans ALL actual residual Hom. Different source-target ordered packet pairs use distinct physical tilt variables (targets disjoint), so choose cross blocks giving any desired residual matrix from all overfull packet kernels to all underfull cokernels. If no opposite packets, internal already correct sign; otherwise choose residual injective or surjective according sign of sum sigma, exact global rank loss removed.

Use actual tilt rates internal + eta*chosen cross, eta small finite nonzero: Schur on FIRST derivative block T0=direct sum internal gives true global full desired first-derivative rank. Then use these fixed rates in actual finite third-vector perturbation with separate small parameter epsilon', common pure core labels and radial S fixed. Schur from original split tangent map gives actual min(MCD,RS). All local tangent columns true; no block treating grouped factors as arbitrary pure points, no repeated tensor rank numerics.

## Scope

This proves a broad high-order near-equal CRITICAL-side theorem for r>=7 with even high population t, even recipient count P0, C even and A1 divisible2s, moderate populations. It removes global ratio and exterior all-slab obstruction in that scope: always FOUR packets, any two together leave ample outside actual labels. Does NOT cover odd t, odd P0, exact endpoint populations or arbitrary width divisibility; both floor/ceil may not both pass parity. Need additional exact parity/subblock geometry for full arbitrary high-order AOP. No Lean or literature novelty claim.
