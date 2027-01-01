# Fixed low integer remainder bases (h=2,3,4): 26 actual perfect packets and symbolic all-C/growth

2027-01-02 JST. New exact finite-base candidate to complement accepted CP1642 half-ratio lower-C split-section band. For h=2,3,4 and r=1,...,2h+ceil(h/2)+1 (the small positive integer remainders BELOW prior Band lower threshold), one deterministic actual perfect packet check per pair, 26 total, all PASS. Then symbolic actual all-C base from full packet restriction and group direct, and accepted physical split-sector induction. Not broad finite sweep, not assumed numerical generic rank beyond fixed bases. 
For actual core (4,B,A), A≥B≥64 (can use lower if literal base width fits), G=A+B+1,P=4AB. For listed h,r, exact fixed n=P−H where H=hG+r. Together CP1642 covers r from0 through B−ceil(h/2) for h=2,3,4 conditional these exact seeds audited. r0 divisible H=hG direct star grouping for h≤min(A,B). This closes thin lower remainder near integer ratio, not upper half ratio or entire min4.

## 1. Literal small core base choices

For each h∈{2,3,4}, r from1..r_min−1, r_min=2h+ceil(h/2)+2, choose
 B0=max(r+ceil(h/2),h+1), ell=ceil((B0+h+2)/r), G0=ell r, A0=G0−B0−1≥h+1,
 H0=hG0+r=(h ell+1)r, P0=4A0B0, n0=P0−H0, T0=h ell+1.
All actual rows in computed table satisfy A0,B0≤13≤target64, n0≥T0, n0≥H0+h (literal scalar checks; table below). G0/H0 ratio h+1/ell, ell≥2. Old exact all-C proof from ONE actual perfect packet with ell physical external last coordinates, T0 ordinary labels and n0−T0 true aux. Generic core tuple n0 actual pure radials S. For each of ell coordinate groups designate h ordinary labels with actual last vector same coordinate e_j; one extra actual ordinary label e has last vector (1,...,1). Need h projected core tangent sum per group rank hG0 (coker r), and actual extra U_e map onto direct sum of ell group cokers, total width ell r=G0. Then actual tangent array full perfect rank ell H0. Exact GF certificate §4 checks these actual matrices. 
 
Pure field-lift: all ordinary/core/aux inputs integer mod1009 with nonzero echelon pivots. Radial S rankn0 and actual raw full tangent matrix rank from common quotient S and group plus extra; hence nonzero integer minor in actual raw marked tensor map (or equivalently finite-field quotient plus original radial matrix), rank lower over C. Universal expected/raw upper gives exact. In particular same physical old tuple supports all partial packet restriction below, no generic arbitrary normal assumption.

## 2. Symbolic all-C from single perfect packet per base

True raw ordinary core star sums of h or h+1 labels nondefective: since min(A0,B0)≥h+1, specialize distinct actual A/B coordinates and pairwise nonparallel first4 lines; offdiagonal raw cells at most two independent first arms, diagonals distinct. Generic independent raw stars. Choose remaining old actual pure radial projections modulo raw sum as in symbolic binary local proof, yields generic projected group sums rank hG0 (independent) or H0 (full), as r<G0 and hG0<H0<(h+1)G0. Intrinsic opens on old n0 labels, common with perfect packet.
For arbitrary distinguished C≥1, ordinary t+w=n0. If t≤hC or≥(h+1)C, direct grouping via old projected h independent or h+1 full. Mixed middle t=hC+b, 0<b<C.
- Lower tG0≤CH0 ⇔ b ell≤C. Use b full actual perfect packets consuming ell coordinate groups each and one extra ordinary label; remaining coordinates h labels independent via strong group rank. If b=0 safe. 
- Upper b ell≥C: use floor(C/ell) full packets, leftover c'<ell coordinates need exactly h c'+1 ordinary labels when c'>0. Partial packet actual full: from ell-group perfect witness RESTRICT to any c' coordinate groups, keep their h ordinary and SAME extra ordinary with restricted last vector all1. Remaining former selected ordinary labels in other groups treated as auxiliary radial marks (all n0 original pure core radials S unchanged). Baseline groups still independent and extra projected onto selected c' group cokers onto because full original stack onto. Thus full true c'H0. Other ignored ordinary labels no issue. Number used hC+ceil(C/ell)≤t.
Each chosen packet rank intrinsic open on unrestricted full n0 actual pure tuple, same old n0 radial labels, symmetry finite intersection across disjoint coordinate blocks. This proves all-C fixed n0 exact, not just perfect sample. Projected rank min(tG0,CH0), add Cn0 actual common radial. No assertion old arbitrary marked types. 

## 3. Symbolic split-section growth

Use accepted CP1642 actual first4 2+2 physical split-section dual-Rado nonincreasing ratio with integer h, invariant H_current=hG_current+r. Grow actual A0→A by1 fixed B'=B0 then B0→B fixed B'=A. Because B0≥r+ceil(h/2), per-word target/anchor cap L≤r, h+2L≤2B', h,L≤B'−1 if h≤B0−1 (B0≥h+1), true split block positive sections. Old n≥H+h table, growth n+=4B'−h while H+=h preserves. Exact t0≤H_new≤old n guard. Thus old H0 seed extends to target H=hG+r, n=P−H with no new tensor checks. 
For fixed h2,3,4, combine r=0 integer divisible star groups, these r1..r_min−1 seeds, and CP1642 r≥r_min until B−ceil(h/2) (if B≥64 nonempty). Consecutive H all, ordinary band from ceil((P−[hG+B−ceil(h/2)])G/[hG+B−ceil(h/2)]) through floor((P−hG)/h) (since C_H at H=hG=(P−hG)/h). Exact adjacent counts. Thin near-upper-half and upper-half input separate, no universal claim.

## 4. Fixed base certificate source and observed exact logs

Prime1009, deterministic xorshift32 seed formula. Generate n actual core pure factors, first T0 ordinary assigned to perfect groups as above. Compute S row echelon, genuine core tangent columns reduced modulo S (first factor unit variations, A/B unit variations). For each h-label group rank hG0 and store actual r-dimensional quotient by that group's span. Extra label genuine tangent columns reduced modulo all group sums and concatenate, rank G0 means onto direct sum ell*r. Baseline last vectors coordinate, extra all1, exactly raw actual projected tangent rank ell h G0+G0. Actual nonzero pivot products recorded. The quotient algorithm uses sorted pivots, row ordering irrelevant to nonzero. Replay standalone:
```javascript
const P=1009;
function seedrng(seed){let x=seed>>>0;return ()=>{x^=x<<13;x^=x>>>17;x^=x<<5;x>>>=0;return 1+x%(P-1)}}
function inv(x){let a=x,b=P-2,r=1;while(b){if(b&1)r=r*a%P;a=a*a%P;b>>=1}return r}
function prod(a,b,c){let v=new Int32Array(a.length*b.length*c.length),u=0;for(const x of a)for(const y of b)for(const z of c)v[u++]=x*y*z%P;return v}
function unit(n,j){let a=new Int32Array(n);a[j]=1;return a}
function basis(dim){return {dim,rows:Array(dim),piv:[],input:[],det:1}}
function reduce(v,B){for(const c of B.piv){let f=v[c];if(f){let row=B.rows[c];for(let z=c;z<B.dim;z++){let x=v[z]-f*row[z]%P;v[z]=x<0?x+P:x;}}}return v}
function add(v,B,id){reduce(v,B);let c=0;while(c<B.dim&&!v[c])c++;if(c===B.dim)return false;let a=v[c],iv=inv(a);B.det=B.det*a%P;for(let z=c;z<B.dim;z++)v[z]=v[z]*iv%P;B.rows[c]=v;let j=0;while(j<B.piv.length&&B.piv[j]<c)j++;B.piv.splice(j,0,c);B.input.push(id);return true}

function packet(h,r,A,B,seed){let P0=4*A*B,G=A+B+1,H=h*G+r,n=P0-H,ell=G/r,T=h*ell+1;
 let rnd=seedrng(seed),aa=[],bb=[],cc=[],S=basis(P0);
 for(let i=0;i<n;i++){let a=Array.from({length:4},rnd),b=Array.from({length:A},rnd),c=Array.from({length:B},rnd);if(i<T){aa.push(a);bb.push(b);cc.push(c);}add(prod(a,b,c),S,i)}
 if(S.piv.length!==n)return {h,r,A,B,seed,G,H,n,T,ell,rankS:S.piv.length};
 const free=[];for(let i=0;i<P0;i++)if(!S.rows[i])free.push(i);
 const tmpl=(i)=>{let raw=[];for(let j=0;j<4;j++)raw.push(prod(unit(4,j),bb[i],cc[i]));for(let j=0;j<A;j++)raw.push(prod(aa[i],unit(A,j),cc[i]));for(let j=0;j<B;j++)raw.push(prod(aa[i],bb[i],unit(B,j)));return raw.map(v=>{reduce(v,S);return Int32Array.from(free.map(j=>v[j]));})};
 let groups=[],rem=[],ranks=[],dets=[];
 for(let j=0;j<ell;j++){let Q=basis(H),idx=0;for(let i=j*h;i<(j+1)*h;i++)for(let v of tmpl(i))add(v,Q,idx++);groups.push(Q);ranks.push(Q.piv.length);dets.push(Q.det);let f=[];for(let i=0;i<H;i++)if(!Q.rows[i])f.push(i);rem.push(f)}
 if(ranks.some(x=>x!==h*G))return {h,r,A,B,seed,G,H,n,T,ell,rankS:S.piv.length,ranks};
 let E=basis(ell*r),idx=0;
 for(let v of tmpl(T-1)){let u=new Int32Array(ell*r),k=0;for(let j=0;j<ell;j++){let vv=reduce(Int32Array.from(v),groups[j]);for(let f of rem[j])u[k++]=vv[f];}add(u,E,idx++);}
 return {h,r,A,B,seed,G,H,n,T,ell,rankS:S.piv.length,detS:S.det,ranks,dets,rankE:E.piv.length,detE:E.det,want:G,rankTotal:ell*h*G+E.piv.length,wantTotal:ell*H};
}
for(let h=2;h<=4;h++){let rmin=2*h+Math.ceil(h/2)+2;for(let r=1;r<rmin;r++){
 let B=Math.max(r+Math.ceil(h/2),h+1),ell=Math.ceil((B+h+2)/r),G=ell*r,A=G-B-1,seed=20270102+h*100000+r*1000+A*30+B;
 let x=packet(h,r,A,B,seed);if(x.rankS!==x.n||x.rankE!==x.want||x.rankTotal!==x.wantTotal||x.n<x.H+h||x.n<x.T)throw Error(JSON.stringify(x));
 console.log([x.h,x.r,x.A,x.B,x.ell,x.G,x.H,x.seed,x.n,x.T,x.rankS,x.detS,x.ranks.join(","),x.dets.join(","),x.rankE,x.detE,x.rankTotal,x.wantTotal].join("\t"));
}}
```
Exact observed logs, tabs columns h r A0 B0 ell G0 H0 seed n0 T0 rankS detS baselineRanks baselinePivotProducts rankExtra detExtra rankTotal expected:
```tsv
2	1	3	3	7	7	15	20471195	21	15	21	915	14,14,14,14,14,14,14	263,923,531,304,652,425,656	7	837	105	105
2	2	4	3	4	8	18	20472225	30	9	30	572	16,16,16,16	205,540,501,73	8	981	72	72
2	3	4	4	3	9	21	20473226	43	7	43	923	18,18,18	460,75,526	9	47	63	63
2	4	6	5	3	12	28	20474287	92	7	92	529	24,24,24	801,507,934	12	110	84	84
2	5	3	6	2	10	25	20475198	47	5	47	443	20,20	748,37	10	327	50	50
2	6	4	7	2	12	30	20476229	82	5	82	265	24,24	788,289	12	729	60	60
3	1	4	4	9	9	28	20571226	36	28	36	1005	27,27,27,27,27,27,27,27,27	856,682,132,15,218,1003,328,966,184	9	654	252	252
3	2	5	4	5	10	32	20572256	48	16	48	639	30,30,30,30,30	783,700,359,880,351	10	31	160	160
3	3	6	5	4	12	39	20573287	81	13	81	977	36,36,36,36	248,879,77,133	12	698	156	156
3	4	5	6	3	12	40	20574258	80	10	80	582	36,36,36	724,992,95	12	137	120	120
3	5	7	7	3	15	50	20575319	146	10	146	61	45,45,45	657,780,352	15	472	150	150
3	6	9	8	3	18	60	20576380	228	10	228	556	54,54,54	723,313,933	18	364	180	180
3	7	4	9	2	14	49	20577231	95	7	95	643	42,42	887,900	14	764	98	98
3	8	5	10	2	16	56	20578262	144	7	144	694	48,48	113,664	16	624	112	112
3	9	6	11	2	18	63	20579293	201	7	201	818	54,54	688,193	18	420	126	126
4	1	5	5	11	11	45	20671257	55	45	55	268	44,44,44,44,44,44,44,44,44,44,44	715,331,932,13,790,796,937,25,787,181,417	11	246	495	495
4	2	6	5	6	12	50	20672287	70	25	70	462	48,48,48,48,48,48	979,722,542,381,778,221	12	973	300	300
4	3	6	5	4	12	51	20673287	69	17	69	969	48,48,48,48	283,260,255,86	12	333	204	204
4	4	5	6	3	12	52	20674258	68	13	68	259	48,48,48	650,193,163	12	649	156	156
4	5	7	7	3	15	65	20675319	131	13	131	296	60,60,60	575,234,963	15	19	195	195
4	6	9	8	3	18	78	20676380	210	13	210	378	72,72,72	675,9,630	18	959	234	234
4	7	11	9	3	21	91	20677441	305	13	305	266	84,84,84	142,782,334	21	135	273	273
4	8	5	10	2	16	72	20678262	128	9	128	324	64,64	819,600	16	318	144	144
4	9	6	11	2	18	81	20679293	183	9	183	118	72,72	388,516	18	201	162	162
4	10	7	12	2	20	90	20680324	246	9	246	659	80,80	332,799	20	927	180	180
4	11	8	13	2	22	99	20681355	317	9	317	297	88,88	433,76	22	129	198	198
```
All 26 exact PASS one seed each; independent reviewer actual raw/quotient replay recommended, no discovery or broad new tensor sample. Old CP1642 split growth accepted separate; only geometric full→partial packet extraction and exact bases new. No universal min4 or AOP claim.
