# Positive half f: arbitrary even selected cluster up to P−1, with multiple actual bridge targets

30 December 2026. Exact extension candidate of AOP-HalfDensity-PositiveF-FourExtra-BridgeTarget-ActualIndividualLiteralCapacity.md. This consumes the same genuine bridge block-triangular proof. General group size 2m≤P-1, m>=2, with actual low reserve and two-pole selected-label rank. No independent literal N per label, no numerical cutoff or arbitrary larger cluster.

## 1. Group architecture and exact constants

Retain n>=3,A>=n+1,R=A-n,P=a-2,F=(n+1)P,C=g+f. One selected group has 2m extra low donors, paired into m. Assign H high targets (each with dedicated low donor) balanced across pairs H_i=floor/ceil(H/m), then balance each H_i across its two moment donors (actual D_j=floor/ceil(H_i/2)). Every D_j>=2 if H>=4m. When H(C+F)<=2m E, every D_j<=E/(C+F)+1; EF>=C(C+F) suffices D_j<=floor(E/C). Every actual donor's normalized moment G active set is chain-prefix per prior. For low elimination partition 2m extras into m two-donor clusters using the same V0, and split each dedicated donor set into clusters size2/3. Exact selected data q_sel=(2n+1)H+2mn <=2m E/P+2mn=2m K/P<K. This is why 2m<P is the only selected-label size condition and no larger grouping asserted.

Define
 B0=3(R-1), B1=B0+2R(n+1), Bm=m(B1+P-1),
 Lmin=2(n+1)+max(2(n+1),ceil(C/R)),
 Hmin=max(4m,ceil(m Lmin/(n+1))).
Assume group H satisfies
      H>=Hmin,   H(C+F)<=2m E-Bm,
      2EF >= (C+B1+P Lmin)(C+F),
      EF >= (C+(m-1)(n+1)(A-1))(C+F).
As in four-source, cap_i=floor((2E-C H_i-B1)/P)>=Lmin by H_i<=2E/(C+F)+1 and second gate. Sum caps>= (n+1)H by aggregate first gate paying each floor loss <=P-1. Hence choose integer individual literal-label counts L_i∈[Lmin,cap_i] totaling all (n+1)H labels.

## 2. Actual distinct bridge reserves across all pairs

List H full high targets consecutively (n+1 labels each), allocate consecutive label runs of lengths L_i to the m pairs. Since each L_i≥4(n+1), any split actual target straddles at most TWO adjacent pairs, each pair meets at most two split targets (first and last), and total split targets <=m-1. Denote by t_i the count of its split target labels assigned pair i, t_i<=2(n+1). Ordinaries are whole targets, L_i-t_i>=max(2(n+1),ceil(C/R)), enough distinct-target pairings and common capacity. Actual spare polynomials on each whole target attached only to its assigned literal pair, while each split target has pure degree-two spare on its two adjacent pairs (all four actual extra donors). Spare coefficients remain SHARED per actual target donor. Moment Ns untouched. 

Each split-target label assigned pair i uses its own n-1+R=A-1 physical index reserve, all reserves disjoint across the WHOLE selected group, chosen in common active G prefix across ALL 2m donors. Available common count >= EF/(C+F)-C >= (m-1)(n+1)(A-1) by last gate. Thus enough for all split-target labels (at most (m-1)(n+1)). Reserve both donor columns on n-1 pivots and a single donor's R other columns. Every split target's literal row sees its two pairs, but on chosen split-target selected columns it sees ONLY its own label columns because physical X support globally disjoint. Actual P×P pivot plus quotient invertible exactly as accepted R polynomial proof.

For pair i total active columns>=P L_i+B1>=P L_i+R t_i+B0, common count>= (n-1)L_i+R t_i by balanced donor counts and R(L_i-t_i)>=C. Remove all its split-target reserves (both donor columns, size (P+R)t_i), ordinary total >=P(L_i-t_i)+B0 and common >=(n-1)(L_i-t_i). Run actual pair bundle allocation on full-target ordinary labels with remaining common/exclusive pools. All ordinary X supports avoid their own pair split-target coords, and ordinary target spare on every other pair zero. Thus EVERY ordinary row is zero on ALL selected split-target columns across group. Ordinary rows full by previous pivot and double-bundle rank. Consequently entire chosen literal minor block triangular between ordinary rows first and split-target rows last, with each latter P×P diagonal full. Other-pair leakage into ordinary columns is in lower block and harmless. All actual J coprime and complement bases and determinant nonzero conditions meet common finite actual open. Sequential coefficient theta,T and physical selected-data release same as four-source. This proves actual rank on the true tangent domain.

## 3. Group-level combination

Choose any integer partition of e0 extra donors into even groups 2m<P, independently use their respective capacities (m≥2 as above; m=1 use accepted tighter pair capacity and minimum), and optional singleton attached to one pair of size2, as before. For largest even group one may take 2m=2 floor((P-1)/2). If e0 odd, first reserve one pair and singleton (size3) then partition e0-3 even extras into even groups of at most this max. If e0 even partition directly. No singleton when e0 even, etc. Each selected group size <=P-1 (singleton+pair size3<P).

Each m-group integer H capacity floor[(2m E-Bm)/(C+F)], with explicit Hmin and E gates above; m=1 use B0=3(R-1). Singleton capacity floor[E/(C+F)] with no bundle allowance. Feasible if each capacity at least min, h>=sum minima, common K>Af, moment gate EF>=C(C+F), all used groups' E gates, and
     Delta>= number_of_capacity_groups*(C+F)+sum_group Bm
(where singleton B=0, accepted pair B0, and each larger group Bm above). This pays all floor losses by exact e0E=h(C+F)+Delta. All groups physically realize rank and common opens on one global data tuple. Grouping reduces per-group rounding much further for large P and f while paying only stated fixed reserve cost. For finite arithmetic any alternative allowed. Four-source uses tighter B1 and bridge minima for m=2; may retain separately. No new numerical B_a promotion.