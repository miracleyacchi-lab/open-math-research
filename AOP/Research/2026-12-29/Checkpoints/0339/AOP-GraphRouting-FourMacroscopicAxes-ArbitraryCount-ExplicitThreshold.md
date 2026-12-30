# Four macroscopic base axes, arbitrary other dimensions/count, explicit uniform threshold

30 December 2026 JST. Corollary of AOP-GraphRouting-HighThroughput-SparseSharedStars-FourScaledBase.md and the accepted high-occupancy three-halves gate. Unlike a fixed-aspect scaling family, this permits entirely varying factor dimensions, arbitrary number of additional factors, no minimum-axis condition, and arbitrary chosen last dimension. Exact threshold below is deliberately loose, not optimized.

## Theorem and explicit sufficient S

Fix real 0<ε≤1. For any actual base with vector dimensions a_i≥2, N=prod a_i, S=sum(a_i−1), suppose FOUR distinct actual base axes have a_i≥ε S. All other axes and even their number may vary arbitrarily. Let d≥2 be any actual last dimension with d≤N−S. For all S≥S0(ε) as explicitly defined below, every secant rank of this balanced Segre format is expected.

Set the constants
    J=ceil(32/ε²), K=ceil(8/ε²),
    R=12(J−1), E0=4R+4, D0=10(E0+2),
    C_M=max(32,2D0+1),
    P0=2+4/ε,
    Bmax=E0+max(1,ceil(8P0)),
    W0=4(3J+2Bmax K+2+400 P0/ε),
    Cmax=5+ceil(200 W0/ε).
It suffices
    S≥max(
      5, R+2, 16/ε, 16/ε⁴, 2K/ε,
      4(J+24J²+1)/ε,
      16 C_M/ε²,
      200(Cmax+3J+Bmax K+K+12)/ε
    ).
One can take the ceiling of this real maximum. The large constants only simplify exact greedy inequalities.

## Proof for d≥3

At least N≥ε⁴ S⁴. For either adjacent critical p=floor/ceil(Nd/(S+d)), q=N−p≥S since d≤N−S and N−S integer.

Let X=N/(S+d), G=X(d−1)/(S+1). If X≥3S/2, then G is increasing with d and for d≥3,
    G≥2N/[(S+1)(S+3)]≥ε⁴ S²≥S+4≥S+3+1/d
(using S≥5 and S≥16/ε⁴). Thus the exact high-occupancy theorem applies with no minimum or count of other axes.

If X<3S/2, then q≤3S²/2+1≤2S². Also N≥ε⁴ S⁴≥4S² implies p=N−q≥q. Choose three of the four macroscopic axes as tag axes, the fourth as designated x_0 address, all other actual axes as extra address with fixed center coordinate. Their actual full tangent arms are still included. Let b be largest power of 2 not exceeding half the smallest of the four chosen dimensions. Then b≥ε S/4≥4, b≤half each chosen dimension, and n0=min_i(t_i−b) among chosen tag axes is ≥ε S/2, while n0≤S+1≤2S.

Use the four-axis sparse shared field center code. J b²≥2S²≥q and K n0²≥2S²≥q, K≤n0 by the threshold. The field has b>J+24J² elements, so the greedy J layer choice excluding affine triples exists exactly: at any stage at most J previously used elements and at most 24 J² affine-pattern completions are forbidden. Select active centers evenly over the field x_0 values as in that proof.

For a local width 1≤D≤S and M=floor/ceil(qD/S), M≤q. If q<16(S+R+2), then M≤32S (since S≥R+2). If D<10(E0+2)=D0, M≤2S D0+1≤(2D0+1)S. In either small case M≤C_M S≤b² by the threshold, so select a single distance-three layer and proper equitable coloring. Otherwise the shared channel exact balancing conditions q≥16(S+R+2), D≥10(E0+2) hold. Thus all actual channel assignments exist.

The source count per address is Pmax=M+ceil(M/b)T, T=sum chosen tag dims−1≤S, so Pmax/q≤2+T/b≤P0. The number of address copies in the private coloring is therefore bounded by ceil(P0) in small case, or ceil(8P0) in shared case (floor(q/4)≥q/8 since q≥8); local channel multiplicity B0≤Bmax. Importantly no dependence on the number of extra address factors: an actual terminal address outside the fixed extra-coordinate slice can differ in at most one extra coordinate, hence receives arms from the unique restored center address only. All four-code local source frequency proofs remain literal for arbitrary additional axes.

The high-throughput path gate is now uniform:
    Lsrc=J(2b+T)≤3J S,
    Ltar=B0 K n0≤2Bmax K S,
    Fcap=1+ceil(100 Pmax/n0)≤(2+400P0/ε) S,
    W=4(Lsrc+Ltar+Fcap)≤W0 S,
    Ccap=5+ceil(100W/n0)≤Cmax.
Here Pmax≤P0 q≤2P0 S² and n0≥εS/2. The final threshold ensures n0≥100(Ccap+3J+B0 K+K+12). Thus every actual local floor and ceil graph capacity is proved by the high-throughput physical theorem, all D≤S, for each exact critical q. The common-open width-S split proves both actual critical ranks without assuming any congruence or fixed-aspect condition. All ranks by subset and span extension.

## d=2

Choose one of the four macroscopic original base factors, of dimension d′≥εS, as the new last axis, putting the old two-dimensional last factor inside the new base. This is simply permutation of actual factors. New base dimension N′≥2(εS)³ (other three macroscopic factors plus old factor 2), new S′=S+2−d′≤S+1 and S′≥5 by the threshold/remaining three macroscopic factors. Since S≥2, 
    X′=N′/(S′+d′)≥ε³ S².
Also d′−1≥ε S/2 (S≥2/ε), S′+1≤2S, giving
    G′=X′(d′−1)/(S′+1)≥ε⁴ S²/4.
For S≥16/ε⁴ these imply X′≥3S′/2 and G′≥S′+3+1/d′ (d′≥3; use X′≥16 S/ε≥16S and G′≥4S, S≥5). Thus use the high-occupancy theorem directly in the permuted format, no d=2 graph inference.

The condition d≤N−S is the chosen-last balanced requirement; for large S the other axes are automatically not unbalanced because removing any one base axis leaves at least three macroscopic base factors, product≫S+d after including d. This observation is not needed for the actual rank proof. No expected-dimension claim for d>N−S; known unbalanced formulas remain separate. The proof gives genuine exact ranks for all shapes satisfying this sufficient region, even arbitrary many additional binary axes and irregular changing dimensions, but not shapes without four macroscopic base axes.
