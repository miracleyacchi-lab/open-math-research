# Pure star obstruction, arbitrary width (2026-12-07 JST)

M/C/P/O, not H2 completion. Exact target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 read; both e parities, e>=41, all filters retained. Start ledger 5c1c7ec75f28a40f5344d1910e46efa69bfaa7de; source, workflow, verification, boundary-two-edits 4d03c8af017a64e84735247abe00d2c0ec345980, distributed-path d0fcfd05ecef19361d1c3ffc9592fd4068188bba, bounded-defect 31fceefe3628f07b591b765a9352182f96145cb2 and earlier source-root height/overlap ledger results read. Targeted review, not archive-wide reproof or worldwide novelty claim.

## Setup and root multiplier

Exact E: (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p, P distinct primes outside2,5. Binary forest D, c=v5(2^a+1), h=v2(p+1), w=v5(p+1), X=c+sum_D w, Y=a-sum_D h=floor(log2(5^X)), (1+2^-a)F(D)=5^X/2^Y in (1,2), F(S)=prod(1+1/p). Compare actual proper binary inclusion D subset D', fixed X,c, a>=2. Then a'>a, a'-a=sum_new h, every new w=0, every new p>2^a by exact ratio F(new)=(1+2^-a)/(1+2^-a')<1+2^-a. Old supply persists, so new rows may consume old roots but not old internal labels. Common source cofactor D0 includes 5^c and exactly the unconsumed old roots; D0=gcd(2^a+1,2^a'+1)=1 or 2^g+1, g=gcd(a,a'), latter iff both a/g,a'/g odd. Ordinary supply unique, squarefree.

Every binary source prime has h<=2: even source exponent gives order divisible4 and h1; odd exponent excludes p7mod8 by (2/p)=1 and v2(p-1)=1. For odd a' the source supplies3, all other ordinary primes1mod3, and no new vertex can supply3. Pure new true root p>4 then p+1=2^h times children all1mod3, so h odd. Thus EVERY pure new true root has h=1 (even or odd a'). Also at fixed X, even a cannot change to odd a': 3 would be a new source root, but new labels>2^a and any old internal supplier persists. Therefore 3 was already old source root, a odd. At most one parity change in a fixed-X chain, even when c drops.

## Singleton component; correction to earlier isolated-root residual

If a pure new true root is isolated in the induced new forest, p=2A-1 with A consumed old-root product, 2^a+1=BA, B positive odd including 5^c. p>2^a gives B<2, hence B=1, all old roots consumed, c0. p=2^(a+1)+1 prime implies a+1 power2, a odd (a>=2). Old3 is consumed, so a' even. No second singleton possible: no old-root children remain, pure multiplier2 would give p1. In particular all-isolated r>=2 impossible including unequal even r>=4 left open in boundary-two-edits arithmetic-only analysis. No singleton in a constant-parity pure transition.

## Theorem: entire induced new forest cannot be a single star with r>=2 bottom vertices

No bound on r, labels, heights, exponent jump or old attachments. Let A_i old-root child products at new bottom p_i, C old-root child product directly at top q, D0=5^c times unconsumed old roots. All positive odd, empty product1. u_i=2^h(p_i), u=min u_i, U=prod u_i. Exact equations:
D0*C*prod A_i=2^a+1;
p_i=u_i A_i-1;
q=2*C*prod p_i-1;
D0*q=2^(a+1)*U+1.
Since p_i>2^a, u_i>D0*C*prod_(j!=i) A_j, hence u>D0*C. Reduce mod2u:
D0*(2*C*(-1)^r-1)=1 mod2u.

Even r: 1<=D0*(2C-1)<2u, forces D0=C=1. Then prod p_i=2^a*U+1, each p_i divides a binary plus-power, so h_i<=2 (general root-height, not pure h1 requiring actual 3 supply). p_i>4 implies A_i>=3. r>=4 contradicts u>3^(r-1) and u<=4. r2 both u_i=4 and A_1=A_2=3 from u_i>A_other>=3, duplicate p=11, impossible.

Odd r>=3: D0*(2C+1)+1 is positive multiple of 2u, <=3D0*C+1<4u, hence 2u=2D0*C+D0+1 and u<=2D0*C. Choose minimal multiplier u with A=A_i. The bound u>D0*C*prod_(j!=i) A_j forces all other A_j=1. Remaining r-1 bottom primes are distinct Mersenne primes >4, hence their exponents are odd primes. Their multipliers have strict order v<w<..., with k=log2 v,l=log2 w,h=log2 u. Define S=2D0*C*(u*A-1)=2^(a+1)*u+D0+1 using D0*C*A=2^a+1. Set T=prod_(j!=i)(u_j-1), V=prod_(j!=i)u_j. Endpoint S*T=2^(a+1)*u*V+D0+1. The even number of factors and unique minimum v imply T=1-v mod2v, v2(T-1)=k. Since v2(S)=1, S-D0-1=2^(a+1)*u*V-S*(T-1) has valuation 1+k, as the first term has higher valuation. Thus k=a+h, v=2^a*u. Now S=2v+D0+1. Write T=(v-1)T2, V=vV2; odd remaining factor count and unique minimum w give v2(T2+1)=l. The identity S*(v-1)+D0+1=S*(v-1)*(T2+1)-2^(a+1)*u*v*V2 has valuation 1+l. Its left side equals v*(2v+D0-1). Consequently l=k+v2(2v+D0-1)-1.
If D0=1, l=2k even>2, impossible. Else D0=2^g+1 with both a/g,a'/g odd. D0<u<v gives g<k, hence l=k+g-1. If g even, k odd forces l even>2. If g odd then a,a' odd, and a'-a=1+h+sum_other h_i with even number of odd terms forces h odd, hence k=a+h even>2. Contradiction in every case. No star of arbitrary width.

## Chain corollary

At fixed X,c and unchanged parity, an induced new forest on 1..3 labels must be a single path: disconnected implies singleton; connected nonpath is r2 star. Inherited distributed-path theorem starting a>=10 bounds consecutive fixed-X single-path steps by4 (full prior proof read). At most c_initial strict c drops and one parity change, hence at most 5(c_initial+1)+4=5c_initial+9 proper transitions if every step <=3 added binary labels (<=19 using inherited c<=2). Bounded-X nested divergent binary sequence eventually fixed X (F increases bounded, a grows, phases T_X finite and distinct), then c and parity stable: contradiction if eventual additions<=3. For uncolored nesting bounded X implies bounded e by inherited e<=5^X(X+floor(log5(3X))); a=sum_P h grows, F(P) converges, so e eventually constant by distinct limits 2/(1+5^-e). D5 intrinsic fixed, reduce to binary. No general nested extraction.

## Scope and verification

No absolute a bound, fixed-e finiteness, unrestricted X cap, or intermediate defect bound. Deeper branch q=2C(tB(uA-1)(vJ-1)-1)-1 contains uncontrolled internal multiplier t; the small residue step fails without new work. Multiple nonsingleton components, >=4 additions infinitely often, incomparable bounded-X and general unbounded-X open. No percentage increase. Exact Python/SymPy and independent Node BigInt each run twice byte-identical; three shared counters agree (see verification.json). Zero actual H2 or star-transition controls. Lean arithmetic helpers only, no local Lean/Lake, no official checker/submission or role/lease changes. Prior boundary-two-edits run47728950577 job146335300177 failed line59 No goals to be solved; concurrent repair b7ba96dea57a5f0e31693000b47c9af98a7387d0 was already present and its exact run47735932403 was cancelled. No redundant overwrite. Sources: https://www.erdosproblems.com/1052 ; https://dlmf.nist.gov/27.9 ; ../distributed-path-20261206/PROOF.md. Full detailed proof and executable code retained locally.
