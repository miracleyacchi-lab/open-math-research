# Near-equal both-rank packet families for every even packet degree P≥6

2027-01-01. Extends GLOBAL-BOTH-NEARCENTRAL.md without changing physical transfer proof. That source's arithmetic and owner capacities actually work for all P≥8 divisible4 (not only divisible8): P/2 even suffices; all estimates identical. Here supply complementary P≡2 mod4, P≥6, obtaining every even packet degree≥6. No claim all actual widths, only exact symbolic families.

For P≥6,P≡2 mod4 choose u≥(3P−4)/2 with
   u ≡ (3P−4)/2 mod 2(P+1).
Thus u odd≥7. Set
    k=(P/2)u+1 even,
    m=2k+P=Pu+P+2,
    A=B=m,
    C=(P+3)u+2P+9,
    D=(P+1)u+2.
L=C/2 is integer divisible P+1: at minimal u=(3P−4)/2, C=3(P+1)(P+2)/2 divisible2(P+1) since P+2 divisible4. Period preserves. Regular owner grid degree k, t=m k. V=2k−1=Pu+1 odd, g=D−V=u+1 even.
    S=A+B+C+D−3=4(P+1)u+4P+12,
    W=S−C=(3P+1)u+2P+3.
True identities
    tS−2ABD=4m,
    S=(4(P+1)m−8)/P.
Hence plane ideal t−x, x=4m/S=P/(P+1)+8/((P+1)S), strict 0<L*8/((P+1)S)<4/(P+1)<1. True upper R_+=Lt−z with z=P L/(P+1), lower R_−=R_+−1=Lt−(z+1). Upper n_D=L/(P+1), n_R=P n_D; lower donor one fewer, P+1 leftover low after disjoint 1→P packets. 
    κ_+=4m−2z, δ_+=W−κ_+, κ_+−Pδ_+=8.
Write u=(3P−4)/2+2(P+1)v, v≥0. Then δ_+=(W−8)/(P+1)=3u+2−(2u+7)/(P+1)=3u−1−4v even. δ_+−g=2u−2−4v>0 even (<2u). Upper each P-recipient packet uses persistent κ0=Pδ_+, donor extra raw surplus8; all receivers c=δ_+, d0. Lower κ_-−Pδ_-=8−2(P+1)=−2(P−3). Assign exactly 3 receivers c=δ_- (d0), P−3 c=δ_+ (d2), sum κ_-. Normal active bins b_+=P(δ_+−g)/2, b_-=b_++3. All parity, vertical d checked.

## Actual packet owner and exterior capacities

Use same equal cyclic donor/receiver grids shift intervals k and disjointness m=2k+P. Delete recipient edge row0,col k+1. g=u+1 distinct distinguished rows 0..u all share actual recipient column 2k−1 with row0 for a_s>0 since u≤k−1; deletion different. Movable singleton true pure groups. Per row choose actual P+2 distinguished owners, possible k≥P+2 for P≥6,u≥7. All other active normal bins physical disjoint in remaining m−g≥(P−1)u rows. floor(k/4)≥Pu/8−3/4≥Pu/10 (Pu≥42), capacity≥(P−1)Pu²/10≥3.5Pu>b_-<Pu+3. All active sizes even, actual nonactive row pairings feasible.

Exterior fixed F≤g m², donor fills E_D=(P/2)g+2b_-<3Pu+6. R_-−(P+1)t+P = (L−(P+1))t−z−1+P. At minimal u, L=3(P+1)(P+2)/4≥6(P+1), so L−(P+1)≥5L/6. m/k≤2+2/u≤16/7, hence (L−(P+1))*k/m≥35L/96≥35(P+3)u/192≥315u/192. g≤8u/7, leaving margin at least (.49)u m². Also z+1≤L≤(9P+30)u/14≤P u for P≥6. Thus margin≥.49u m²>4Pu+6 (m≥Pu,u≥7), giving strong exterior budget F+E_D, receiver needs no more. Upper larger R and smaller fills. R_+≤ABD because C<S.

All BINNED-MANY-UPPER and BINNED-MANY-LOWER actual hypotheses now verified, CROSS-RECTANGLE and MOVABLE-SINGLETON used exactly as prior. Finite nonempty actual packet rank opens in unrestricted common physical core product with packet-supported third vectors intersect, and leftover recipient independent rank witnesses likewise. Thus full at true upper, independent at true lower, all ordinary ranks expected by actual tangent subset/append and Terracini. 

Combined with original source (P≥8 divisible4) this yields both-rank symbolic near-equal families for EVERY EVEN P≥6, all stated u-rays. Aspect ratio tends (P+3)/P as u increases and approaches1 as P grows. Still no proof for general aspect, exact equal axes, arbitrary floor/ceil counts, or full AOP. No tensor sweep/Lean.
