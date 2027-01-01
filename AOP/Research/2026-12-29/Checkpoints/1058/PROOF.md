# Explicit polynomial ORDER5 families with LINEAR true room, both signs, strict actual Hamming gates
2027-01-01. Stronger explicit arithmetic than order8 note SHA d2a65677731d150346bc6689600b4285c4e82938ecb5df4f2a56e90aa34fd233 and mixed-Burgess order≥18: minimum actual nonfused order5, BOTH signs of genuine room proportional to u, exact polynomial formulas no prime, Fourier, Weil, Linnik or probabilistic arithmetic. Uses the accepted actual nonfused Hamming local gate CP1031 and CP1016 arbitrary-room true one-point projection; directly verifies all new positive-slope capacities (not previous slope box). Candidate until independent review. No complete AOP/Lean claim.
## 1. Actual families and exact congruences
Fix actual order5 (real split d; core actual A_* width a, one actual extra rest A width ρ, B,C; s_A=2), ell=4,t=2,kappa=5,T=11,V=9, base E width w=6≥max(4,ell+2,s_A+2), all variables actual physical factors. Two families:
**Upper critical, σ>0:** choose K≡1 mod22, K≥10^7, W=5K. Choose beta≡10 mod11 nearest below W/44, alpha=(W−1)/2−beta positive. Then alpha≡3 mod11, S=alpha+beta=(W−1)/2≡2 mod11. For Z→∞ positive integers Z≡10 mod11 let z=K Z, so z≡10. Actual core dims (a,ρ,b,c)=(alpha z+1,z,S z−1,beta z+1). Sum W z+1. Define
  u=(Wz−28)/11, D=11 K z², N0=11 z,n=N0−5, σ=3 z,
  v=K z²−5 z,m=v−u.
u integral because W z≡5*10≡6≡28 mod11; all positive eventually. |σ|≤n eventually.
**Lower critical, σ<0:** choose K≡13 mod22, K≥10^7, hence odd and K≡2 mod11, W=5K. Choose beta≡5 mod11 satisfying additionally 2 beta≡W−1 mod3 (one residue mod33), nearest below 3W/110. Let alpha=(W−1−2 beta)/6 integer (parity and mod3), positive for large K; alpha≡9 mod11 since W≡10,6alpha≡10−1−10. S=alpha+beta≡3. For Z→∞ positive integers Z≡10 mod11, z=K Z≡9. Actual core dims (a,ρ,b,c)=(S z−1,z,5(alpha z+1),beta z+1). Sum W z+5. Define
  u=(Wz−24)/11,D=55 K z²,N0=55 z,n=N0−5,σ=−5 z,
  v=5K z²−25 z,m=v−u.
u integral because W z≡10*9≡2≡24 mod11; all positive eventually, |σ|≤n. These are exact positive rational/integer constructions; nearest-below error ≤11 or ≤33, so all asymptotic slope inequalities below rigorous uniformly over K≥10^7 in the two AP classes. K thereafter chosen fixed, Z→∞. No arithmetic prime/modulus assumptions.
## 2. Exact actual sum, product, h and critical room
For either family set P(z)=(alpha z+1)(beta z+1)(S z−1) with S=alpha+beta. Its constant is −1, linear coefficient −alpha−beta+S=0, so Q(z)=(P(z)+1)/z² is an integer polynomial. Let A=1 upper, A=5 lower; actual core product M=A z P(z). Core sum upper Wz+1=11u+29, lower Wz+5=11u+29. Thus actual G=Σ_{4 actual core factors}(width−1)=11u+25, no artificial fused tangent.
Set p=2m+n,d=5p+m,e=4p+m,g=2u+5,q=4g+u. Exact identities:
 upper 5v=5Kz²−25z=11zu+3z; lower 5v=25Kz²−125z=55zu−5z.
Subtract5u from both: 5m=n u+σ. Then d+G=11(m+u)+5(n+5)=11v+5N0=D; e+q=9v+4N0=(9D−N0)/11. With N0=11 A z, D=11 A K z² this is e+q=9 A K z²−A z.
Show h=(Z Q(z)−9)/11 integral:
 upper residues alpha3,beta10,S2,z10≡−1; P factors=(31,101,19)≡(9,2,8), P≡1 mod11, Q=(P+1)/z²≡2. Z≡10 ⇒ ZQ≡9.
 lower alpha9,beta5,S3,z9; P factors=(82,46,26)≡(5,2,4), P≡7, Q≡8/4≡2, Z≡10⇒ZQ≡9. These are exact modular inverses of nonzero z². Q integer polynomial, h positive eventually. Directly,
  M−(e+q)=A z(P+1)−9A K z²=A K z²(Z Q(z)−9)=D h.
So actual true r=d h+e, 0<e<d, h,e are exact Euclidean extraction, and true critical room
  d M−rD=d q−eG=p u−m g=n u−5m=−σ.
Eventually 1≤|σ|≤n<D. No approximate numerical identities, no divisibility-only relaxation, composite D permitted. Both actual rank sides and rooms genuine. All exact arithmetic independent of downstream tensor proof.
## 3. Actual limiting dimensions and explicit uniform K margins
At fixed K choose Z arbitrarily large in its AP. Write positive limiting slopes x=a/u, y=b/u, c_s=c/u, r_s=ρ/u (limits of these ratios, not current variable values).
Upper: x=11alpha/W≈5.25, y=11S/W≈5.5, c_s=11 beta/W≈.25, r_s=11/W>0. Lower: x=11S/W≈2.0333, y=55alpha/W≈8.6667, c_s=11 beta/W≈.3, r_s=11/W>0. Sum exact11. All factors grow including tiny actual rest factor, K remains fixed. From nearest-below residue error ≤33 and K≥10^7, obtain strict rational intervals
 upper 5.24<x<5.26,5.49<y<5.51,.24<c_s<.26;
 lower 2.02<x<2.05,8.65<y<8.68,.29<c_s<.31.
Combined x>2,y>5.4,.24<c_s<.31, 0<r_s<10^−6. Also
 upper n/u→121/W, |σ|/n→3/11;
 lower n/u→605/W=121/K, |σ|/n→1/11.
Hence both n/u<1/50000 eventually (K≥10^7), and n,|σ| genuinely Theta(u), d≈D=Theta_K(u²). This is the small linear-room capacity regime, with physical A_* distinct from expanded full A product P_A=aρ (two actual factors). Need actual h/u² lower bound since s_A=2, star and h now same degree. Directly from exact h=(M−e−q)/D and e+q<D, M=aρbc,
 upper h/P_A→S beta/(11K),
 lower h/P_A→alpha beta/(11K) (B slope carries5, D carries5).
Both limits >100 (indeed >90000 for K≥10^7): for upper S/W>.49, beta/W>.24/11; lower alpha/W>8.65/55>.157, beta/W>.29/11>.026, with W=5K. More importantly
 upper and lower h/u²→ 11 alpha S beta/(K W²)
  =55 (alpha/W)(S/W)(beta/W).
Upper lower bound 55*(5.24/11)*(5.49/11)*(.24/11)>.28; lower lower bound 55*(8.65/55)*(2.02/11)*(.29/11)>.04. Thus for both, for sufficiently large Z, h/u²>1/40. P_A=Theta_K(u²) with positive but small coefficient x r_s; h/P_A fixed large, h_j balanced below Theta_K(u). This is NOT the previous s_A≥3 argument "star lower order"; the following strict coefficient comparison is necessary.
## 4. Reverify ALL exact physical sufficient gates at these new slopes
### Core E widths, old C0 portal and actual path quotas
Set B=floor((c−1)/6), first B−1 width6, last 6+(c−1 mod6), all w_j∈[6,11]. B/u→c_s/6≥.24/6=.04 (strict). Balanced h_j floor/ceil h/B, h_j=Theta_K(u) uniform in j, grows; actual f=3 AB factors, w_j≥6≥f+1 and ≥ell+2. Define b*_j=w_j−ell−1=w_j−5≥1, LE=(c−1)−5B, c0=u−LE, q0,g0,G0 as accepted packet. Then LE/u→c_s/6>0, c0/u=1−c_s/6>0.948 in limit, so t c0>u−kappa strictly, min dense L_alpha≥LE→∞. g0/u→2−c_s/6>1.9, G0/u→11−c_s>10.69, q0/u positive. For path edge i, left quota (ell−i+1)g0; maximal left slope≤8, right G0−left >2.69u, hence both at least2 for all i. Actual path coordinate/adjacent two-cell matching uses real G0=Σ actual AB nonradial dims, same accepted nonfused geometry. Main B occupancy g0: safe slope y−2+c_s/6>3.4. Leftover occupation repair+(t+1)c0 =3u−LE−B, since repair per block t b*−1≥1: safe slope y−3+c_s/3>2.4. Upper common additional B column costs1 only. Max physical occupied B group main repair+b*≤17 (b*≤6), leftover repair≤11. No paired-output t1 branch needed.
### Uniform growing-room whole-point allocator: actual local counts
Use accepted CP1016 upper/lower arbitrary room allocator for every exact finite input. As n≥s=|σ|, its exact leftover donor count≤n in either sign (upper s reserve donors, lower allocate s distinct spare terminal slots) and selected F rows≤κn. Each LEFTOVER collection has DS≤n singleton donors and at most2DS+n≤3n paths, hence vloc≤DS+5·3n≤16n and Tloc≤DS+4·3n≤13n actual extra centers; MAIN fixed 1 donor +3 paths. Upper use one shared original p_* core radial outside local collection (main donors grow ~nu), one common B col, one common X row and at most s additional distinct reserve neutral X rows, with exact same true same-point raw projection. All selected actual center/source/neutral row needs ≤20n+O(1) (Tloc≤13n, two base donor rows≤2n, extra reserve row≤n, common filler/row finite); actual safe center B need≤13n. F-tail≤κn. With n/u<1/50000, these ratios <.0004,.00026,.0001 respectively, strictly within a*/u>x>2, safe B/u>2.4,c0/u>.948. Actual slots and original outside-local labels remain literal globally, no independent copies. Lower one new pure point supplies s actual distinct real d-factor replacements as CP1016, not s separate points; n≥s. Growing s is allowed because ALL following counts checked per finite input/asymptotic family, not assumed constant.
### C0 exact role and dimension capacities, explicit star coefficient
Choose K_B=Kbridge=1000 (unrelated to arithmetic K). Lower B/u>.04, so K_B B/u>40, larger than slope of u+b+alpha_rest+K_B (<12; actual rest singleton α_rest=ρ−1). Dense first labels with ≤K_B per E block and ≥dim L_alpha etc as accepted Rado. Gamma bridge one-third actual reserve group count Kbridge min_group/u>1000*.04/3>13, larger than c0/u<1. Greedy reserve bridge after gamma slope Kbridge*(2/3)*B/u−2c0/u>24, required 3(Tloc/u+c0/u)<3.001. All donor repair/E/F/upper shared modes per block bounded independent of u (t,κ,w fixed, B/c0 slope positive, each reserve donor κ−1 F plus one common mode), all h_j→∞, so true fixed role counts fit. FIRST distinguished selected-index actual row jobs at most b+alpha_rest and handled by above. Remaining normal Hall jobs for each own forbidden reserve group at most 17 P_A; all preassigned role totals per slot O(u), max h_j=O_K(u) =o(P_A). As h/P_A→positive >100, exact h−preassign−max h_j≥17 P_A eventually (and h>P_A etc). Same actual label constraints and coordinate bases as CP1031, no invented owner.
C0 centers selected rows and B cols distinct and safe. Retain exact H0=h+q0. Star union cardinal Tloc G0−Tloc(Tloc−1) (two overlaps per pair, no triple actual stars) ≤Tloc G0. This is ORDER u² here, so use explicit bound: Tloc/u≤13/50000, G0/u<12 eventually, hence star/u²≤156/50000=.00312. Reserve/F/special/filler forced other cells 3c0+B+O(B)=O(u). Thus all forced retained/u²<1/250=.004 eventually, whereas h/u²>1/40=.025 and H0≥h. This verifies strict retention even though P_A=Theta_K(u²), not a lower-degree handwave. Named repair neutral cells/labels also fit: repair sum=(2LE−B), /u→c_s/6<.052 in limit (<.1 eventually), each local donor needs one unique X neutral per repair lane, one shared companion per lane; upper common p_* extra count O(s) and common col1. So named counts O(nu)=O_K(u²). These are complement labels, not demanded all retained. Eligible X*b with X=(a_*−3−Dloc)ρ and X/P_A bounded near1, minus named X neutrals and centers, is Theta_K(u³) and dominates H0=Theta_K(u²); s0=P_A b−H0 also Theta_K(u³)≫named original neutrals+centers. Actual safe filler rectangle uses genuine rest factors at noncenter selected indices and safe noncenter B; Θ_K(u³) slots, required O(u), positive. Fixed neutral row assignments and actual C0 source index restrictions thus included. This explicitly checks old s_A=2 capacity issue, not a fixed-n argument.
### Hamming own ordinary rank, E empty-coordinate/neutral capacities
All ordinary fixed masks permit actual Xstar×safe coordinate AB marks (including first B-null, bridge, special B_s nonzero only later open). Choose same-color H_j roster per local collection as accepted CP1031 and rest anchor permutation (same H_j distribution over real rest fibers all local slots, common θ/special/C0 anchor). X·safe=Theta_K(u³), true Lmax=Theta(u), largest color class lower Θ_K(u²). h_j=Θ_K(u)≪class, class> P_R=ρ=Θ_K(u), so same-real-rest support pair and h_j−1 own sites available. w_j≥6≥#real AB axes+1 ensures true special/matched full tangent independence. Empty safe lower X·safe−(h_j+1)(G0+1)=Θ_K(u³)−O_K(u²), enough h−h_j=O_K(u²) actual whole fibers and ceil((vloc−1)h_j/w_j)=O_K(u²) actual other-local simple radial cells (vloc=O(n)=O_K(u)). Exact per-rest reserve neutral counts n_(r,rho) nonnegative by m_rho≤safe≤b−1; total n_res=3P_R w_j b−3h_j−(w_j−1)=O_K(u²). Original E radial count s_j=w_j P_A b−(G0−1)h_j−w_j h−(w_j−1)=Θ_K(u³)−O_K(u²), so after vloc h_j and n_res, remaining actual nonreserve neutrals positive. S total exact r by unchanged algebra. All local ordinary backgrounds full modulo the actual w_j−1 target quotient; Hamming rank proof preserves each actual point's simultaneous factor derivatives and moving-S typed masks. With all actual integer capacity checks eventually true, previous neutral/MDS and CP1016 genuine raw Schur one-point consumer gives both critical ranks and all ranks once independently accepted. This is actual order5 both-sign linear-room explicit existence for these fixed ell,t,k and explicit K residues; no assumptions of arbitrarily dense generic tangent matrices or number-theoretic asymptotic input. Scope not order4 (its P_A scaling different), not arbitrary packet or all AOP.
## 5. Exact regression (arithmetic and strict rational LIMITING coefficients)
Source SHA 3c0a4d7dad5d6826e97e2aa2df896f9a24b1e3e04784cd399129351bbd5d28ad, raw stdout SHA 7bedc45f4776ec6f4c105a66c1ea5cb71d7b3c05a8f4aa288c989187cd5c603a, rc0. Chooses explicit K22000001/22000013, alpha,beta via exact residue floor, verifies all 13 listed strict rational coefficient bounds each sign (including star vs h/u²), and 6 exact polynomial arithmetic instances with true r/room. No full finite predicate check of these smallest instances, no giant tensor; the asymptotic proof above supplies actual gates for all sufficiently large Z in each AP. Preserve raw large integers exactly.
--- BEGIN EXACT verify_order5_explicit_linear_room.py ---
#!/usr/bin/env python3
"""Order5 explicit polynomial linear-room arithmetic & exact limiting capacities.
No actual large tensor computations. Every chosen family has all factors growing."""
from fractions import Fraction as F
import json,math
T,V,ell,t,kap,k,w=11,9,4,2,5,4,6
def residue_floor(x,r,p):
    return r+p*((F(x)-r)//p)
def setup(sign):
    K=22000001 if sign==1 else 22000013;W=5*K
    if sign==1:
        beta=residue_floor(F(W,44),10,11)
        alpha=(W-1)//2-beta
        assert (alpha%11,beta%11)==(3,10)
        assert 2*(alpha+beta)+1==W
    else:
        # beta =5 mod11 plus 2 beta = W-1 mod3, one class mod33.
        b0=next(b for b in range(33) if b%11==5 and (2*b-W+1)%3==0)
        beta=residue_floor(F(3*W,110),b0,33)
        alpha,rem=divmod(W-1-2*beta,6)
        assert rem==0 and (alpha%11,beta%11)==(9,5)
        assert 6*alpha+2*beta+1==W
    assert min(alpha,beta)>0
    return K,W,alpha,beta
def limits(sign):
    K,W,alpha,beta=setup(sign);s=alpha+beta
    if sign==1:
        xs,ys,cs=F(11*alpha,W),F(11*s,W),F(11*beta,W);lam=F(121,W)
        hp=F(s*beta,11*K)
    else:
        xs,ys,cs=F(11*s,W),F(55*alpha,W),F(11*beta,W);lam=F(605,W)
        hp=F(alpha*beta,11*K)
    rest=F(11,W);pa=xs*rest;hu=hp*pa
    assert xs+ys+cs+rest==T
    wb=cs/w;LE=(w-ell-1)*wb;c0=1-LE;g0=t-wb;G0=T-cs
    safeM=ys-g0;safeL=ys-((t+1)-LE-wb)
    # all exact sufficient strict LIMITING margins, not finite tensor ranks.
    checks={
      "positive slopes":min(xs,ys,cs,rest)>0,
      "linear n room small cone":lam<F(1,100000),
      "n/slot source rows":20*lam<xs,
      "safe centers":13*lam<min(safeM,safeL),
      "F tail":kap*lam<c0,
      "dense C0":t*c0>1,
      "path edge quotas":g0>0 and ell*g0<G0,
      "B-null label margin":1000*wb>1+ys+rest,
      "gamma bridge margin":1000*wb/3>c0,
      "reserve bridge margin":1000*wb*F(2,3)-2*c0>3*(13*lam+c0),
      "actual normal Hall limit":hp>2*(3*(2*w-1-ell-1)-1),
      "C0 retained star limit":13*lam*G0<hu/2,
      "H0 positive limit":hu>F(1,30),
    }
    assert all(checks.values()),checks
    return {"sign":sign,"K":K,"W":W,"alpha":alpha,"beta":beta,
      "slopes":[str(xs),str(rest),str(ys),str(cs)],"n/u":str(lam),"h/PA":str(hp),"h/u2":str(hu),
      "safe_M/u":str(safeM),"safe_L/u":str(safeL),"star_upper/u2":str(13*lam*G0),"strict_margins":checks}
def run(sign,j):
    K,W,alpha,beta=setup(sign);s=alpha+beta;Z=10+11*j;z=K*Z
    P=(alpha*z+1)*(beta*z+1)*(s*z-1)
    Q,rem=divmod(P+1,z*z);assert rem==0
    h,rem=divmod(Z*Q-9,11);assert rem==0
    if sign==1:
        core=(alpha*z+1,z,s*z-1,beta*z+1)
        u,rem=divmod(W*z-28,11);assert rem==0
        D=11*K*z*z;n=11*z-5;sig=3*z;v=K*z*z-5*z;A=1
    else:
        core=(s*z-1,z,5*(alpha*z+1),beta*z+1)
        u,rem=divmod(W*z-24,11);assert rem==0
        D=55*K*z*z;n=55*z-5;sig=-5*z;v=5*K*z*z-25*z;A=5
    m=v-u;p=t*m+n;d=(ell+1)*p+m;e=ell*p+m
    g=t*u+kap;q=ell*g+u;G=g+q;M=math.prod(core);r=d*h+e
    assert sum(core)-k==G==T*u+(ell+1)*kap
    assert M==A*z*P and M==D*h+e+q
    assert m*kap==n*u+sig and D==d+G and d*q-e*G==-sig
    assert d*M-r*D==-sig and min(core)>0 and min(m,h,u,n)>0 and 0<e<d and 1<=abs(sig)<=n<D
    return {"sign":sign,"j":j,"K":K,"alpha":alpha,"beta":beta,"Z":Z,"z":z,
      "core":core,"d":d,"u":u,"D":D,"n":n,"sigma":sig,"h":h,"r":r,"room":d*M-r*D}
print(json.dumps({"limits":[limits(s) for s in (1,-1)],"arithmetic":[run(s,j) for s in (1,-1) for j in (1,2,100)]},indent=2))

--- END EXACT verify_order5_explicit_linear_room.py ---
--- BEGIN EXACT RAW OUTPUT ---
{
  "limits": [
    {
      "sign": 1,
      "K": 22000001,
      "W": 110000005,
      "alpha": 52500011,
      "beta": 2499991,
      "slopes": [
        "577500121/110000005",
        "11/110000005",
        "605000022/110000005",
        "27499901/110000005"
      ],
      "n/u": "121/110000005",
      "h/PA": "137499509999982/242000011",
      "h/u2": "79405983662430314997822/266200036300001650000025",
      "safe_M/u": "2337499973/660000030",
      "safe_L/u": "852499922/330000015",
      "star_upper/u2": "1860072742242/12100001100000025",
      "strict_margins": {
        "positive slopes": true,
        "linear n room small cone": true,
        "n/slot source rows": true,
        "safe centers": true,
        "F tail": true,
        "dense C0": true,
        "path edge quotas": true,
        "B-null label margin": true,
        "gamma bridge margin": true,
        "reserve bridge margin": true,
        "actual normal Hall limit": true,
        "C0 retained star limit": true,
        "H0 positive limit": true
      }
    },
    {
      "sign": -1,
      "K": 22000013,
      "W": 110000065,
      "alpha": 17333347,
      "beta": 2999991,
      "slopes": [
        "223666718/110000065",
        "11/110000065",
        "190666817/22000013",
        "32999901/110000065"
      ],
      "n/u": "121/22000013",
      "h/PA": "51999884999877/242000143",
      "h/u2": "11630643614299918993686/266200471900278850054925",
      "safe_M/u": "211095411/31428590",
      "safe_L/u": "634333857/110000065",
      "star_upper/u2": "1851422280422/2420002860000845",
      "strict_margins": {
        "positive slopes": true,
        "linear n room small cone": true,
        "n/slot source rows": true,
        "safe centers": true,
        "F tail": true,
        "dense C0": true,
        "path edge quotas": true,
        "B-null label margin": true,
        "gamma bridge margin": true,
        "reserve bridge margin": true,
        "actual normal Hall limit": true,
        "C0 retained star limit": true,
        "H0 positive limit": true
      }
    }
  ],
  "arithmetic": [
    {
      "sign": 1,
      "j": 1,
      "K": 22000001,
      "alpha": 52500011,
      "beta": 2499991,
      "Z": 21,
      "z": 462000021,
      "core": [
        24255006184500232,
        462000021,
        25410002079000041,
        1154995894499812
      ],
      "d": 51653454992832315546004749,
      "u": 4620000420000007,
      "D": 51653455043652320166004851,
      "n": 5082000226,
      "sigma": 1386000063,
      "h": 6366916433974697352868112174076,
      "r": 328873231465436452911304833959266320392997491907922690789,
      "room": -1386000063
    },
    {
      "sign": 1,
      "j": 2,
      "K": 22000001,
      "alpha": 52500011,
      "beta": 2499991,
      "Z": 32,
      "z": 704000032,
      "core": [
        36960009424000353,
        704000032,
        38720003168000063,
        1759993743999713
      ],
      "d": 119939088277888736384011107,
      "u": 7040000640000012,
      "D": 119939088355328743424011264,
      "n": 7744000347,
      "sigma": 2112000096,
      "h": 14783951084784780373552154163685,
      "r": 1773173614253990719998017562773950069884516267393128058351,
      "room": -2112000096
    },
    {
      "sign": 1,
      "j": 100,
      "K": 22000001,
      "alpha": 52500011,
      "beta": 2499991,
      "Z": 1110,
      "z": 24420001110,
      "core": [
        1282050326895012211,
        24420001110,
        1343100109890002219,
        61049782994990011
      ],
      "d": 144313428476415894260413547553,
      "u": 244200022200000502,
      "D": 144313428479102094504613553100,
      "n": 268620012205,
      "sigma": 73260003330,
      "h": 17788384894104802563694623346014411,
      "r": 2567102811126350346003330698820263703056624360421913435162869535,
      "room": -73260003330
    },
    {
      "sign": -1,
      "j": 1,
      "K": 22000013,
      "alpha": 17333347,
      "beta": 2999991,
      "Z": 21,
      "z": 462000273,
      "core": [
        9394007707001273,
        462000273,
        40040055230018660,
        1385996660997544
      ],
      "d": 258267697786830480263270489,
      "u": 4620005460001611,
      "D": 258267697837650540323288235,
      "n": 25410015010,
      "sigma": -2310001365,
      "h": 932566702681138333486894488996,
      "r": 240851855334113229276212873079074236766370046589105622625,
      "room": 2310001365
    },
    {
      "sign": -1,
      "j": 2,
      "K": 22000013,
      "alpha": 17333347,
      "beta": 2999991,
      "Z": 32,
      "z": 704000416,
      "core": [
        14314678410668607,
        704000416,
        61013417493361765,
        2111994911996257
      ],
      "d": 599696423019508101883707999,
      "u": 7040008320002456,
      "D": 599696423096948193403735040,
      "n": 38720022875,
      "sigma": -3520002080,
      "h": 2165415654298152858502740315877,
      "r": 1298592022233049993955943088070024247523230434035312813679,
      "room": 3520002080
    },
    {
      "sign": -1,
      "j": 100,
      "K": 22000013,
      "alpha": 17333347,
      "beta": 2999991,
      "Z": 1110,
      "z": 24420014430,
      "core": [
        496540407370067339,
        24420014430,
        2116402919300986055,
        73259823509870131
      ],
      "d": 721568323139647653361279865549,
      "u": 244200288600085266,
      "D": 721568323142333856535880803500,
      "n": 1343100793645,
      "sigma": -122100072150,
      "h": 2605477175449953983189953212990651,
      "r": 1880029796468048839515506466694152525121412394811591308784709335,
      "room": 122100072150
    }
  ]
}
--- END EXACT RAW OUTPUT ---
