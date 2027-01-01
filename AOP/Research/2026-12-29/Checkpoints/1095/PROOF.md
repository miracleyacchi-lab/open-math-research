# Completion of actual normal-frame base formats with minimum 3 or small cores

2027-01-01. Independent addendum candidate to cyclic normal-frame sources SHA0e77f06618f988a0b24656260c12af6b2b80687bd2a9ee936d086d08b8866daa and SHA50198dbdd40d046c8fa417fbb717978e90711b116a07a28343dc33e83b0d9a5b. Uses EXACT same notion NormalFrame in arbitrary-factor extension source SHA9b2f0602e7a46eda8017a7422ef8f988cf0c268b5a05ab6fb7e9493a83757bc0. New analytic minimum3 cyclic case, plus seven fixed small physical normal frame witnesses needed to cover base classification. No dimension sweep. No Lean. 

## 1. Minimum3 actual cyclic frame for B even ≥4 and B odd ≥7

Take d=A−1=2, B≥4, r=2(B−1), H=B+2, G=B+1. Let t=floor(B/2), gaps g_0=g_t=1, all others2. These two short gaps nonadjacent in cyclic order for B≥4. Actual pure Fourier marks x_s=(ζ^{sa}) a=0,1,2, y_s=(ζ^{s b_j}) for r distinct roots, same as large-aspect source. Representative latest interval, all residues covered once/twice (adjacent gaps sum≥3), exactly H double residues. Base actual conormal unique via edge total equation r c=0 as before, support S={1,2,2t,2t+1}. Matrix F0 true entries (1,0)−1,(0,1)+1,(2,0)+1,(1,1)−1,(1,t)+1,(0,t+1)−1,(2,t)−1,(1,t+1)+1. All distinct. Projected widths G and normalized owner normal chart exactly as prior derivation; no missing middle small-gap rows (d−2=0). Remaining large rows
- Left L_j=2j+1 j=1..t−1,
- Right R_j=2j mod r j=t+1..B−1.
Only ACTUAL x_s[1] frequency modes c_k needed. Arc formula from source general d computation remains true at d=2: original forward arc 0→2t, displaced arc 1+k→2t+1+k. Its actual derivative V row on Fourier column f is +1 for left iff f outside [2,2t+1], and −1 for right iff f inside this interval. This follows directly from same residue/row/column system (prescribed arc length 2t<r for B≥4); no reliance on earlier d≥3 frequency choices. 

### B even = 2t≥4

Left columns f_L=(t+j−1)2+2 modulo r. They are distinct, their values either ≥2t+2 or final wrap0; outside [2,2t+1], all avoid S. Right columns f_R=3+2(j−t−1), j=t+1..2t−1, values odd 3..2t−1; inside interval and avoid S. Disjoint both sets. Single actual mode k=2t−1: left L_j−f_L≡2t−1 mod r (since k_L=−2t+1), right R_j−f_R≡2t−1. Within each block it occurs exactly diagonal because indices span <r/2, different j differ by nonzero multiples of2. Cross blocks zero by arc interval. Thus derivative missing-row minor is exact diagonal (+1 left,−1 right) times c_k, nonzero. Includes B4 with r=H=6 (left f0, right f3). 

### B odd = 2t+1≥7

Left f_L=(t+j−1)2+2 as above but no wrap (max 4t−2<r=4t), outside. Right j=t+1..2t−1 choose f_R=3+2(j−t−1), odd 3..2t−1 inside; final j=2t wrap0 choose f=4 (valid t≥3, inside and not S). Distinct all and avoid S. Choose three genuine mode shifts k_L=−2t+1 mod r, k_R=2t−1, k_E=−4 mod r. Left block has nonzero determinant polynomial: with only c_{k_L} nonzero it is diagonal. Right odd-column portion k_E absent by parity (rows even, columns odd imply odd shift); its square submatrix on first t−1 right rows diagonal under only c_{k_R}, so nonzero polynomial. Final right even f4 column sees only k_E (k_L,k_R odd), nonzero exactly in wrap0 row, because all other right rows distinct nonzero multiples2; coefficient −1. Thus right block polynomial nonzero. Cross left/right blocks zero by arc availability. Product nonzero over characteristic zero even if c modes shared across blocks, so choose one simultaneous actual nonzero amplitude tuple yielding full derivative minor. No claim B5 here (finite witness below).

As previous source: Fourier columns S plus chosen unused frequencies, center support diag nonzero, scale missing rows by ε, limit block determinant nonzero. Therefore finite actual pure perturbation normal span H. This establishes NormalFrame for (3,B) in stated B; exact all-owner generic and every H-subset follows unchanged. In all cases r≥H.

## 2. Seven fixed small actual witnesses (not sequential dimensions)

Need precisely pairs (3,5),(4,4),(4,5),(5,5) not covered by cyclic cases but with r≥H, and triple small cores (2,2,3),(2,3,3),(3,3,3). The binary cube (2,2,2) already actual parity frame, no repeated computation. For each of these seven, fixed nonzero integral actual factor labels are in raw JSON below. Independently compute actual pure radial rows, exact radial rank r; for each actual owner append ALL genuine core tangent rows (replace one actual factor by unit coordinate at a time), get annihilator exactly one line in M^* (ambient dimension P). Stack true normal vectors, rank H. This is enough: radial rank r gives W^* dimH; each actual projected tangent width G; full normal span proven. Modular nonzero minors lift to characteristic zero for those exact integer inputs; exact upper on dimensions follows true tangent width G after owner radial quotient. To justify that H normal line vectors computed mod1009 correspond to actual rational normal lines, choose same row pivots (integer nonzero determinants mod prime), solve homogeneous system in each chart (free coordinate fixed1); rational denominators nonzero mod prime and normalized rational solutions reduce to modular ones. Stack independent minor mod prime therefore nonzero rational. No abstract finite field rank extrapolation.

Generator used deterministic RNG only to find seven actual label tuples. Every one passed first trial. Raw marks saved, independent direct verifier uses no RNG, no projection or generator-specific intermediate matrices. Actual normal frame then generic via rank opens/permutation. No repeat needed except independent replay on immutable inputs.

### Raw witnesses JSON

```json
[{"dims":[3,5],"marks":[[[808,613,149],[512,859,148,725,517]],[[935,727,667],[625,935,17,446,97]],[[976,803,116],[506,371,180,196,844]],[[616,815,428],[184,619,928,963,917]],[[764,849,62],[187,807,683,205,236]],[[603,54,342],[55,207,541,235,280]],[[294,577,380],[212,480,791,711,337]],[[688,495,910],[639,203,208,643,58]]]},{"dims":[4,4],"marks":[[[628,899,376,777],[723,101,249,534]],[[805,29,181,968],[1005,399,936,62]],[[942,576,216,864],[699,17,507,755]],[[846,493,350,59],[210,888,89,38]],[[905,651,386,95],[964,627,192,914]],[[725,629,386,234],[43,956,167,320]],[[148,213,249,5],[416,393,190,651]],[[170,904,723,163],[506,121,898,192]],[[841,945,272,36],[259,90,1004,931]]]},{"dims":[4,5],"marks":[[[9,18,868,675],[206,655,224,511,496]],[[947,791,37,101],[255,946,637,391,636]],[[275,246,6,464],[915,754,459,669,463]],[[294,564,801,840],[164,647,559,920,822]],[[953,24,777,510],[355,63,835,818,96]],[[430,63,266,40],[453,13,90,503,65]],[[945,163,888,412],[634,921,540,465,728]],[[300,746,923,544],[183,589,881,666,361]],[[219,984,991,603],[422,223,225,708,986]],[[555,725,13,753],[752,362,743,814,217]],[[315,357,204,366],[864,778,984,634,326]],[[341,259,670,551],[828,295,929,896,332]]]},{"dims":[5,5],"marks":[[[314,69,33,61,777],[762,665,924,877,576]],[[331,766,222,929,588],[911,599,264,931,499]],[[384,222,925,584,668],[746,467,896,603,475]],[[544,478,316,228,158],[845,254,369,146,154]],[[689,790,192,925,338],[889,224,984,589,161]],[[479,678,250,741,21],[641,898,504,557,42]],[[422,711,466,352,197],[474,714,543,415,709]],[[576,931,390,490,924],[912,757,130,370,246]],[[63,66,171,482,721],[876,68,20,263,647]],[[479,522,650,309,396],[324,487,393,920,250]],[[799,990,930,848,245],[622,777,438,94,525]],[[529,989,712,672,76],[464,263,290,853,51]],[[282,381,264,555,230],[456,317,776,420,605]],[[428,131,142,940,15],[676,288,346,431,875]],[[8,845,665,233,343],[911,861,202,169,269]],[[1006,697,998,771,356],[374,98,725,355,86]]]},{"dims":[2,2,3],"marks":[[[944,423],[575,545],[897,492,408]],[[818,14],[862,677],[786,111,908]],[[600,273],[863,286],[140,761,80]],[[588,636],[707,896],[926,914,982]],[[394,612],[253,767],[649,173,966]],[[779,397],[648,360],[653,834,865]],[[834,623],[25,115],[251,878,63]]]},{"dims":[2,3,3],"marks":[[[839,641],[633,46,425],[781,153,507]],[[166,866],[342,656,752],[835,670,131]],[[931,445],[898,973,517],[599,228,284]],[[472,332],[402,270,372],[790,601,196]],[[630,854],[85,593,204],[384,439,289]],[[83,826],[753,611,164],[9,546,616]],[[785,81],[909,161,680],[440,854,90]],[[811,865],[784,472,515],[360,782,418]],[[748,934],[770,407,930],[321,13,62]],[[472,213],[977,534,50],[422,820,848]],[[733,878],[103,197,626],[515,69,930]],[[601,238],[682,551,126],[180,399,863]]]},{"dims":[3,3,3],"marks":[[[717,348,17],[670,393,550],[950,483,3]],[[322,282,587],[105,799,1007],[564,743,950]],[[526,192,845],[990,42,921],[564,305,951]],[[686,225,440],[533,329,926],[243,462,210]],[[797,596,197],[444,104,919],[569,633,490]],[[975,798,244],[61,922,564],[342,625,495]],[[245,560,741],[916,85,286],[563,812,958]],[[705,579,206],[32,423,236],[898,487,164]],[[112,926,218],[314,137,943],[709,889,378]],[[206,296,384],[385,628,535],[383,728,2]],[[337,37,478],[668,948,620],[960,883,525]],[[644,376,673],[813,180,742],[33,381,607]],[[910,120,134],[863,643,620],[920,94,90]],[[800,288,58],[508,553,283],[425,79,475]],[[928,566,29],[935,7,218],[320,766,35]],[[84,34,328],[91,750,721],[972,85,688]],[[89,170,816],[232,365,474],[875,198,665]],[[746,748,977],[370,126,48],[867,273,942]],[[162,637,230],[926,1008,613],[967,933,887]],[[874,296,258],[66,705,780],[34,722,249]]]}]
```

### Generator receipt (all trial1)
```
PASS (3, 5) r 8 H 7 trial 1
PASS (4, 4) r 9 H 7 trial 1
PASS (4, 5) r 12 H 8 trial 1
PASS (5, 5) r 16 H 9 trial 1
PASS (2, 2, 3) r 7 H 5 trial 1
PASS (2, 3, 3) r 12 H 6 trial 1
PASS (3, 3, 3) r 20 H 7 trial 1
```

### Exact independent raw checker (no RNG)
```python
import json,itertools,math
W=json.loads('''[{"dims":[3,5],"marks":[[[808,613,149],[512,859,148,725,517]],[[935,727,667],[625,935,17,446,97]],[[976,803,116],[506,371,180,196,844]],[[616,815,428],[184,619,928,963,917]],[[764,849,62],[187,807,683,205,236]],[[603,54,342],[55,207,541,235,280]],[[294,577,380],[212,480,791,711,337]],[[688,495,910],[639,203,208,643,58]]]},{"dims":[4,4],"marks":[[[628,899,376,777],[723,101,249,534]],[[805,29,181,968],[1005,399,936,62]],[[942,576,216,864],[699,17,507,755]],[[846,493,350,59],[210,888,89,38]],[[905,651,386,95],[964,627,192,914]],[[725,629,386,234],[43,956,167,320]],[[148,213,249,5],[416,393,190,651]],[[170,904,723,163],[506,121,898,192]],[[841,945,272,36],[259,90,1004,931]]]},{"dims":[4,5],"marks":[[[9,18,868,675],[206,655,224,511,496]],[[947,791,37,101],[255,946,637,391,636]],[[275,246,6,464],[915,754,459,669,463]],[[294,564,801,840],[164,647,559,920,822]],[[953,24,777,510],[355,63,835,818,96]],[[430,63,266,40],[453,13,90,503,65]],[[945,163,888,412],[634,921,540,465,728]],[[300,746,923,544],[183,589,881,666,361]],[[219,984,991,603],[422,223,225,708,986]],[[555,725,13,753],[752,362,743,814,217]],[[315,357,204,366],[864,778,984,634,326]],[[341,259,670,551],[828,295,929,896,332]]]},{"dims":[5,5],"marks":[[[314,69,33,61,777],[762,665,924,877,576]],[[331,766,222,929,588],[911,599,264,931,499]],[[384,222,925,584,668],[746,467,896,603,475]],[[544,478,316,228,158],[845,254,369,146,154]],[[689,790,192,925,338],[889,224,984,589,161]],[[479,678,250,741,21],[641,898,504,557,42]],[[422,711,466,352,197],[474,714,543,415,709]],[[576,931,390,490,924],[912,757,130,370,246]],[[63,66,171,482,721],[876,68,20,263,647]],[[479,522,650,309,396],[324,487,393,920,250]],[[799,990,930,848,245],[622,777,438,94,525]],[[529,989,712,672,76],[464,263,290,853,51]],[[282,381,264,555,230],[456,317,776,420,605]],[[428,131,142,940,15],[676,288,346,431,875]],[[8,845,665,233,343],[911,861,202,169,269]],[[1006,697,998,771,356],[374,98,725,355,86]]]},{"dims":[2,2,3],"marks":[[[944,423],[575,545],[897,492,408]],[[818,14],[862,677],[786,111,908]],[[600,273],[863,286],[140,761,80]],[[588,636],[707,896],[926,914,982]],[[394,612],[253,767],[649,173,966]],[[779,397],[648,360],[653,834,865]],[[834,623],[25,115],[251,878,63]]]},{"dims":[2,3,3],"marks":[[[839,641],[633,46,425],[781,153,507]],[[166,866],[342,656,752],[835,670,131]],[[931,445],[898,973,517],[599,228,284]],[[472,332],[402,270,372],[790,601,196]],[[630,854],[85,593,204],[384,439,289]],[[83,826],[753,611,164],[9,546,616]],[[785,81],[909,161,680],[440,854,90]],[[811,865],[784,472,515],[360,782,418]],[[748,934],[770,407,930],[321,13,62]],[[472,213],[977,534,50],[422,820,848]],[[733,878],[103,197,626],[515,69,930]],[[601,238],[682,551,126],[180,399,863]]]},{"dims":[3,3,3],"marks":[[[717,348,17],[670,393,550],[950,483,3]],[[322,282,587],[105,799,1007],[564,743,950]],[[526,192,845],[990,42,921],[564,305,951]],[[686,225,440],[533,329,926],[243,462,210]],[[797,596,197],[444,104,919],[569,633,490]],[[975,798,244],[61,922,564],[342,625,495]],[[245,560,741],[916,85,286],[563,812,958]],[[705,579,206],[32,423,236],[898,487,164]],[[112,926,218],[314,137,943],[709,889,378]],[[206,296,384],[385,628,535],[383,728,2]],[[337,37,478],[668,948,620],[960,883,525]],[[644,376,673],[813,180,742],[33,381,607]],[[910,120,134],[863,643,620],[920,94,90]],[[800,288,58],[508,553,283],[425,79,475]],[[928,566,29],[935,7,218],[320,766,35]],[[84,34,328],[91,750,721],[972,85,688]],[[89,170,816],[232,365,474],[875,198,665]],[[746,748,977],[370,126,48],[867,273,942]],[[162,637,230],[926,1008,613],[967,933,887]],[[874,296,258],[66,705,780],[34,722,249]]]}]''')
p=1009
def reduce_cols(A):
    A=[list(map(lambda x:x%p,row)) for row in A]
    n=len(A);m=len(A[0]);free=[];pivot=[];k=0
    for j in range(m):
        b=next((i for i in range(k,n) if A[i][j]),None)
        if b is None: free.append(j);continue
        A[k],A[b]=A[b],A[k];v=pow(A[k][j],p-2,p)
        for l in range(j,m):A[k][l]=A[k][l]*v%p
        for i in range(n):
            if i!=k and A[i][j]:
                v=A[i][j]
                for l in range(j,m):A[i][l]=(A[i][l]-v*A[k][l])%p
        pivot.append(j);k+=1
        if k==n:
            free+=list(range(j+1,m));break
    return A,pivot,free
for sample in W:
    dims=sample['dims'];marks=sample['marks'];P=math.prod(dims)
    G=sum(d-1 for d in dims);H=G+1;r=P-H
    coords=list(itertools.product(*[range(d) for d in dims]))
    radial=[[math.prod(v[a] for v,a in zip(q,c))%p for c in coords] for q in marks]
    assert len(reduce_cols(radial)[1])==r
    normals=[]
    for q in marks:
        mat=[row[:] for row in radial]
        for j,d in enumerate(dims):
            for i in range(d):
                vec=[v[:] for v in q];vec[j]=[int(a==i) for a in range(d)]
                mat.append([math.prod(v[a] for v,a in zip(vec,c))%p for c in coords])
        R,pv,fr=reduce_cols(mat);assert len(fr)==1
        F=[0]*P;F[fr[0]]=1
        for i,j in enumerate(pv):F[j]=-R[i][fr[0]]%p
        assert all(sum(x*y for x,y in zip(F,row))%p==0 for row in mat)
        normals.append(F)
    assert len(reduce_cols(normals)[1])==H
    print('PASS raw physical normal frame',tuple(dims),r,H)
print('PASS 7/7 raw witnesses')
```

Actual checker exit0:
```
PASS raw physical normal frame (3, 5) 8 7
PASS raw physical normal frame (4, 4) 9 7
PASS raw physical normal frame (4, 5) 12 8
PASS raw physical normal frame (5, 5) 16 9
PASS raw physical normal frame (2, 2, 3) 7 5
PASS raw physical normal frame (2, 3, 3) 12 6
PASS raw physical normal frame (3, 3, 3) 20 7
PASS 7/7 raw witnesses
```

### Optional exact analytic sanity for minimum3 modes (integer differentiated equations, not proof extrapolation)
```python
import random

P=1009
def rr(M):
    A=[[x%P for x in row] for row in M]
    n=len(A); m=len(A[0]); piv=[]; j=0
    for k in range(m):
        l=next((i for i in range(j,n) if A[i][k]),None)
        if l is None: continue
        A[j],A[l]=A[l],A[j]
        u=pow(A[j][k],-1,P)
        A[j]=[u*x%P for x in A[j]]
        for i in range(n):
            if i==j or A[i][k]==0: continue
            v=A[i][k]
            A[i]=[(x-v*y)%P for x,y in zip(A[i],A[j])]
        piv.append(k);j+=1
        if j==n: break
    return A,piv

def build(A,B):
    d=A-1;r=d*(B-1)
    t=B//2;gap=[d]*B;gap[0]=1;gap[t]=d-1
    b=[0]
    for g in gap[:-1]: b.append(b[-1]+g)
    reps=[None]*r
    oth={}
    cell=[[] for _ in range(r)]
    for a in range(A):
        for j in range(B):
            cell[(a+b[j])%r].append((a,j))
    for j in range(B):
        for a in range(gap[j]):
            l=(a+b[j])%r
            assert reps[l] is None
            reps[l]=(a,j)
    for l,c in enumerate(cell):
        assert 1<=len(c)<=2 and reps[l] in c
        if len(c)==2: oth[l]=next(x for x in c if x!=reps[l])
    D=sorted(oth);H=A+B-1
    assert len(D)==H
    M=[[0]*H for _ in range(A+B)]
    for j,l in enumerate(D):
        a,k=oth[l];u,v=reps[l]
        M[a][j]+=1;M[A+k][j]+=1
        M[u][j]-=1;M[A+v][j]-=1
    aug=[row+[int(i==j) for j in range(A+B)] for i,row in enumerate(M)]
    R,piv=rr(aug)
    pv=[k for k in piv if k<H]
    assert len(pv)==H-1
    free=next(j for j in range(H) if j not in pv)
    Fv=[0]*H;Fv[free]=1
    for i,j in enumerate(pv): Fv[j]=-R[i][free]%P
    factor=pow(Fv[D.index(t*d)],-1,P)
    Fv=[x*factor%P for x in Fv]
    support={1,d,t*d,t*d+1}
    assert {l for l,x in zip(D,Fv) if x}==support
    assert [Fv[D.index(l)] for l in (1,d,t*d,t*d+1)]==[P-1,1,1,P-1]
    F=[[0]*B for _ in range(A)]
    for l,x in zip(D,Fv):
        a,j=oth[l];u,v=reps[l];F[a][j]=x;F[u][v]=-x%P
    expected={(1,0):P-1,(0,1):1,(d,0):1,(d-1,1):P-1,
              (d-1,t):1,(0,t+1):P-1,(d,t):P-1,(1,t+1):1}
    assert {(a,j):F[a][j] for a in range(A) for j in range(B) if F[a][j]}==expected
    def solve(mode,k):
        row=[0]*(A+B);rhs=[0]*r
        if mode in ('a','b'):
            j=t if mode=='a' else 0
            for a in range(A):
                z=-F[a][j];row[a]+=z;rhs[(a+b[j]+k)%r]+=z
        else:
            a=1
            for j in range(B):
                z=-F[a][j];row[A+j]+=z;rhs[(a+b[j]+k)%r]+=z
        for l,z in enumerate(rhs):
            a,j=reps[l];row[a]-=z;row[A+j]-=z
        # Gauge earlier free coordinate to zero; all missing derivative values gauge independent.
        v=[0]*H
        for i,j in enumerate(pv):
            v[j]=sum(R[i][H+t]*row[t] for t in range(A+B))%P
        assert all((sum(x*y for x,y in zip(M[i],v))-row[i])%P==0 for i in range(A+B))
        return dict(zip(D,v))
    return d,r,D,support,solve

def check(B):
    A=3;d,r,D,S,solve=build(A,B);t=B//2
    L=[2*j+1 for j in range(1,t)]
    R=[2*j%r for j in range(t+1,B)]
    fl=[((t+j-1)*2+2)%r for j in range(1,t)]
    if B%2==0:
        fr=[3+2*(j-t-1) for j in range(t+1,B)]
        ks={2*t-1}
    else:
        fr=[3+2*(j-t-1) for j in range(t+1,B-1)]+[4]
        ks={(-2*t+1)%r,2*t-1,(-4)%r}
    rows=L+R;cols=fl+fr
    assert set(rows)==set(D)-S and not set(cols)&S and len(set(cols))==len(cols)
    ds={k:solve('c',k) for k in ks}
    rng=random.Random(B)
    for trial in range(1,20):
        amp={k:rng.randrange(1,P) for k in ks}
        mat=[]
        for l in rows:
            row=[]
            for f in cols:
                k=(l-f)%r
                row.append(amp[k]*ds[k][l]%P if k in ds else 0)
            mat.append(row)
        _,piv=rr(mat)
        if len(piv)==len(rows):break
    assert len(piv)==len(rows)
    print('PASS minimum3 derivative',B,'r',r,'H',len(D),'rank',len(piv),'trial',trial)
for B in (4,6,7,8,9,10,11,20,21,31):
    check(B)
```

Actual exit0:
```
PASS minimum3 derivative 4 r 6 H 6 rank 2 trial 1
PASS minimum3 derivative 6 r 10 H 8 rank 4 trial 1
PASS minimum3 derivative 7 r 12 H 9 rank 5 trial 1
PASS minimum3 derivative 8 r 14 H 10 rank 6 trial 1
PASS minimum3 derivative 9 r 16 H 11 rank 7 trial 1
PASS minimum3 derivative 10 r 18 H 12 rank 8 trial 1
PASS minimum3 derivative 11 r 20 H 13 rank 9 trial 1
PASS minimum3 derivative 20 r 38 H 22 rank 18 trial 1
PASS minimum3 derivative 21 r 40 H 23 rank 19 trial 1
PASS minimum3 derivative 31 r 60 H 33 rank 29 trial 1
```

### Fixed witness generator source (same receipt, no need rerun)
```python
# Literal actual pure-roster normal-frame witness generator, GF1009.
import itertools, json, random
P=1009
def rr(M):
    A=[[x%P for x in row] for row in M]
    n=len(A);m=len(A[0]);piv=[];j=0
    for k in range(m):
        l=next((i for i in range(j,n) if A[i][k]),None)
        if l is None: continue
        A[j],A[l]=A[l],A[j];iv=pow(A[j][k],-1,P)
        A[j]=[iv*x%P for x in A[j]]
        for i in range(n):
            if i==j or A[i][k]==0:continue
            v=A[i][k];A[i]=[(x-v*y)%P for x,y in zip(A[i],A[j])]
        piv.append(k);j+=1
        if j==n:break
    return A,piv
def null(M):
    A,p=rr(M);m=len(A[0]);f=[i for i in range(m) if i not in p];out=[]
    for k in f:
        v=[0]*m;v[k]=1
        for i,j in enumerate(p):v[j]=-A[i][k]%P
        out.append(v)
    return out
def product(seq):
    x=1
    for y in seq:x=x*y%P
    return x
def analyze(dims,marks):
    coords=list(itertools.product(*[range(d) for d in dims]))
    Pdim=len(coords);G=sum(d-1 for d in dims);H=G+1;r=Pdim-H
    assert len(marks)==r
    radial=[[product([f[c] for f,c in zip(mark,word)]) for word in coords] for mark in marks]
    Wdual=null(radial)
    if len(Wdual)!=H:return None
    normals=[]
    for mark in marks:
        rows=[]
        for a,d in enumerate(dims):
            for j in range(d):
                raw=[0 if word[a]!=j else product([mark[b][word[b]] for b in range(len(dims)) if b!=a]) for word in coords]
                rows.append([sum(v*x for v,x in zip(raw,F))%P for F in Wdual])
        N=null(rows)
        if len(N)!=1:return None
        normals.append(N[0])
    rank=len(rr(normals)[1])
    return rank,H,r
def generate(dims):
    Pdim=product(dims);H=1+sum(d-1 for d in dims);r=Pdim-H
    rng=random.Random(int(''.join(str(d) for d in dims))+20270101)
    for k in range(100):
        marks=[[[rng.randrange(1,P) for _ in range(d)] for d in dims] for _ in range(r)]
        ans=analyze(dims,marks)
        if ans and ans[0]==H:
            print("PASS",dims,"r",r,"H",H,"trial",k+1)
            return marks
    raise Exception(dims)
formats=[(3,5),(4,4),(4,5),(5,5),(2,2,3),(2,3,3),(3,3,3)]
witnesses=[{"dims":list(d),"marks":generate(d)} for d in formats]
print("RAW_JSON="+json.dumps(witnesses,separators=(',',':')))
```
