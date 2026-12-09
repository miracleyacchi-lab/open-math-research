# Adjacent-bad checkpoints: short-jump leaf exclusion and balanced-ray reordering

2026-12-09 JST. M/C/O; original H2 OPEN. Research base d0b1bc7d412b600c709de59bc5e4c961b4650c8c; main advanced through unrelated Friedland changes during preparation. Preserve all original premises of merged PR169273, including both e parities. Dependencies: ../exceptional-defect-checkpoints-20261209/PROOF.md §§1–3,5 (finite jump and first-good Matveev bound); ../two-block-switch-20261209/PROOF.md (single-ray periodic return); ../all-length-fibonacci-20261209/PROOF.md (five exponent bound). Paper-level arguments, not new Lean or official-checker verification.

## 1. Setup
Use E, D2,D5,X,Y,T,k,Q,d of exceptional-defect-checkpoints. T in (1,2), 2X<=Y<3X, Q=2^k+d, d positive odd, g=d/2^k=T/F(S)-1. Fix integer D>=1. Good means d<=D*2^(3k/20); bad means otherwise. A row consumes an odd divisor b of Q (children times charge), has prime label p=2^h b-1, h>=1, and d_next=2^h d-Q/b. Actual terminal states are good. Put K=1000(1+ceil(log2 D)). At a good checkpoint k>=K followed by a good checkpoint k' after m<=2 rows, the inherited finite-jump inequality gives
  17k'<=20(4k+9+ceil(log2(2D))) <=17*(19/4)k.
Hence d<=2^(.151k), d'<=2^(.7135k), g<=2^(-.849k). Every newly added p exceeds 1/g, since each g_i>0 and decreases by (1+g_i)/(p+1). All decimals in these proofs are exact rationals.

## 2. Short good-to-good jumps cannot introduce pure leaves
Stronger: for one row b>2^(k/20); for two nested rows (second consumes first) the first old consumption b>2^(k/20); for two independent rows the combined old consumption P=bc>2^(k/20).

One row: if b<=2^(.05k), then h>.799k. The positive integer b*d'+d=2^h*b*d-2^k is divisible by 2^min(h,k), but b*d'+d<=2^(.7635k)+2^(.151k)<2^(.799k), contradiction.

Two rows: H=2^h,J=2^j,p=Hb-1,P=bc|Q, with c the further OLD consumption, excluding p. Intermediate d1=Hd-Q/b. If nested, d2=Jd1-Q/P, hence
  P*d2+(Jc+1)d=HJPd-(Jc+1)2^k.
Suppose b<=2^(.05k). Then h>.799k and positive b*d1+d is divisible by 2^min(h,k), giving d1>2^(.749k-1)>d2. Thus JP<=2Q/d1<2^(.251k+3). Also d1=(Q/P+d2)/J<Q, so Hd=d1+Q/b<2Q<2^(k+2) and h<k+2. Therefore k'<2.251k+5, d2<=2^(.33865k+.75)<2^(.34k+1). This gives
  0<P*d2+(Jc+1)d<2^(.591k+5)<2^(.799k),
contradicting divisibility by 2^min(h+j,k). Nested first row cannot be a pure leaf; second consumes p.

If independent, d2=Jd1-(Q/P)p and P*d2=HJPd-(Jc+Hb-1)Q. If P<=2^(.05k), both h,j>.799k. Thus P*d2-d is divisible by 2^min(h,j,k) and has absolute value <2^(.799k), giving P*d2=d. Since P|Q and gcd(Q,d)=1, P=1. But ANY pure leaf ell=2^t-1 introduced in this independent pair remains on the final frontier. Here t>.849k and ell|Q_final, so d2=-2^k' mod ell, and d2>=2^(t-1)-1>2^(.7135k). This contradicts goodness, and excludes P=1 as well. This proof allows arbitrary intermediate bad defects, charge expenditures and merges; it imposes no separate bound on any of them.

## 3. Adjacent bad pairs control X,e,leaves
Let J_adj=#{i: prefix i and prefix i+1 are both bad}, including possible bad empty prefix. Count overlapping pairs, not runs. Suppose J_adj<=J0 for one bottom-up order. No bound on isolated bads. The first good checkpoint appears by J0+1 rows. The inherited explicit first-good Matveev bound with J=J0+1 bounds X effectively; hence Y and initial charge are bounded. The all-length Fibonacci bound e+2C5<=F_(Y+2)(X+2C5) in its stated normalization bounds e effectively.

Each jump of length m>=3 between consecutive good checkpoints contributes m-2 adjacent bad pairs; m<=3(m-2). Thus all such jumps account for <=3J0 rows. Initial segment <=J0+1 rows. Short jumps starting at k<K account for <=2K rows, since starting heights strictly increase. Remaining short jumps introduce no pure leaf by §2. Nonpure leaves each spend >=1 unit of X. Hence
  L2<=4J0+1+2K+X,
  L_total<=4J0+1+2K+4X,
because L5<=|D5|<=Y<3X. This bounds leaves, not a, without bounding total bad occurrences.

Residual: if a tends to infinity in exact E with bounded J_adj, fix one of the finitely many X,Y. Construct the tree of admissible histories ending at good checkpoints under the cumulative adjacent-pair budget. Initial jumps <=J0+1 and later jumps <=J0+2 rows. Inherited finite-jump bound gives finite branching. Unbounded a implies an infinite path by Konig. Eventually all jumps have <=2 rows, k>=K, no pure leaves; nonpure rows are finite since X is finite; remaining merges decrease the finite frontier count and stop. Thus the tail is pure unary with infinitely many good checkpoints. If only one ray changes infinitely often, other labels and charge eventually fix an odd cofactor A, d_next=2^h*d-A. If d>A then d_next-A>=2^h(d-A), inconsistent with normalized defect tending to zero on good checkpoints. Otherwise d is in the finite set of positive odd integers <=A. Each successor has at most one predecessor and multiplier, from h=v2(d_next+A). An infinite walk is eventually periodic. The repeating affine word permutes residues modulo its starting prime and eventually returns to 0, producing a larger composite. Thus >=2 rays must change infinitely often. No exclusion of the unrestricted asynchronous multi-ray tail is established.

## 4. Balanced independent pure-unary pair: sorting removes a bad intermediate
At good k>=K suppose distinct frontier primes q,r both lie in [2^(.47k),2^(.53k)] and two independent pure-unary updates end at another good checkpoint. Order by increasing new labels p=Hq-1<=s=Jr-1, H=2^h,J=2^j, A=Q/(qr). This order is admissible; positivity follows from the product formula. Suppose intermediate g1 is bad. Both new labels exceed 2^(.849k), so h,j>.319k and k'>1.638k. Since g0>=2^-k, final g2<=2^(.001k-.85k')<g0/2. From g0-g2<=4/(p+1) we get p+1<8*2^k and h<.53k+3. Badness implies g2<2^(-.85j)*g1, so g1-g2>g1/3. As g1-g2<2/(s+1), this gives s+1<6/g1<6*2^(.85(k+h)), j<.38k+.85h+3.
Final log2 d2<=.001k+.15(k+h+j). Consequently
  h-log2 d2>.0224775k-.45>0,
  j-log2 d2>.04065k-.45>0.
Also A<2^(.06k+1)<2^min(h,j). From exact product A(Hq-1)(Jr-1), d2=A mod 2^min(h,j), so d2=A. Expansion gives HJd=A(Hq+Jr); gcd(Q,d)=1 and A odd imply A=1. If h!=j, the dyadic valuations of the two sides differ. Otherwise Hd=q+r, qr=2^k+d. All four primes q,r,Hq-1,Hr-1 exceed 3; hence Hq=Hr=2 mod 3, so qr=1 and d=1 mod 3. This is inconsistent with qr=2^k+d. Thus the sorted intermediate is good. This applies only to balanced independent pure-unary updates. It does not assert that all pairs are balanced, nor that every history has an all-good ordering.

## 5. Extension and limitations
The two local lemmas use odd old consumption divisors and the positive-integral-defect identities, not the number 5 specifically. For a fixed finite repeated odd-base alphabet with T in (1,2), inherited first-good Matveev bounds Y and initial odd charge under the adjacent-pair budget. Nonpure leaves spend a charge unit; outside the binary forest there are <=Y+1 ordinary rows from full dyadic valuation balance. Thus conditional total ordinary leaf bounds extend to that fixed alphabet. No bound on the alphabet or general UPN finiteness.

Both bounded-X and unbounded-X regimes of original H2 remain OPEN. No universal bound on J_adj or internal exceptions established. In particular a bound on leaves alone does not discharge the merged reduction. Neither a completion percentage nor novelty priority is claimed. No Lean compilation, kernel verification or official submission in this step.

## 6. Arithmetic regression
Independent deterministic BigInt replay executed twice with identical output:
{"blocks":14822,"goodEndpoint":5,"lateGood":4,"badWords":32767,"balancedMargins":4,"mod3":4}
These are overlapping synthetic arithmetic controls, not actual H2 witnesses. Good endpoint controls use D=1 and may have composite synthetic labels. Mathematical proofs above are independent of finite tests. The replay source is given below for reproducibility.

```javascript
function replay(){
const C={blocks:0,goodEndpoint:0,lateGood:0,badWords:0,balancedMargins:0,mod3:0};
const pw=k=>1n<<BigInt(k);
function assert(b){if(!b)throw Error("assertion");}
function good(d,k){return d>0n&&d**20n<=pw(3*k);}
function block(k,Q,b,c,h,j,nested){
const H=pw(h),J=pw(j),P=b*c,d=Q-pw(k),p=H*b-1n;
const d1=H*d-Q/b,A=Q/P*(nested?1n:p),d2=J*d1-A;
assert(Q%P===0n);
assert((b*d1+d)%pw(Math.min(h,k))===0n);
if(nested){
assert(P*d2===H*J*P*d-(J*c+1n)*Q);
assert((P*d2+(J*c+1n)*d)%pw(Math.min(h+j,k))===0n);
}else{
assert(P*d2===H*J*P*d-(J*c+H*b-1n)*Q);
assert((P*d2-d)%pw(Math.min(h,j,k))===0n);
if(d2>0n&&b===1n&&h>=2)assert(d2>=pw(h-1)-1n);
if(d2>0n&&c===1n&&j>=2)assert(d2>=pw(j-1)-1n);
}
C.blocks++;
if(d1<=0n||d2<=0n||p<3n||!good(d,k)||!good(d2,k+h+j))return;
C.goodEndpoint++;
if(k<1000)return;
assert(4*(k+h+j)<=19*k);
assert((nested?b:P)**20n>pw(k));
assert(b!==1n&&(nested||c!==1n));
C.lateGood++;
}
let s=1052;function rnd(n){s=(Math.imul(s,1664525)+1013904223)>>>0;return s%n;}
for(const k of [...Array.from({length:22},(_,i)=>i+3),1000,1100,2000,4000]){
for(let i=0;i<300;i++){
const v=[1n,3n,5n,7n,11n,pw(Math.floor(k/40))+1n],b=v[rnd(v.length)],c=v[rnd(v.length)],P=b*c;
let t=pw(k)/P+1n;if(t%2n===0n)t++;
const Q=P*t;if(Q>=pw(k+1))continue;
for(const nested of [true,false]){
const d=Q-pw(k);
const h=Math.max(2,(Q/(b*d)).toString(2).length+rnd(3));
const d1=pw(h)*d-Q/b;if(d1<=0n)continue;
const A=Q/P*(nested?1n:pw(h)*b-1n);
const j=Math.max(2,(A/d1).toString(2).length+rnd(3));
block(k,Q,b,c,h,j,nested);
}
}
if(k>=1000)block(k,pw(k)+1n,pw(k)+1n,1n,1,1,true);
}
for(let n=1;n<=15;n++)for(let mask=0;mask<(1<<(n-1));mask++){
let J=0,first=-1,prev=-1,long=0;
for(let i=0;i<n;i++){
let z=(mask>>i)&1;
if(z){if(i>0&&((mask>>(i-1))&1))J++;}
else{if(first<0)first=i;if(prev>=0&&i-prev>=3)long+=i-prev;prev=i;}
}
assert(first<=J+1&&long<=3*J);C.badWords++;
}
for(const k of [1000,1001,10000,1000000]){
assert(849*k-2000>713.5*k);
assert(749*k-1000>713.5*k);
assert(7635*k+10000<7990*k);
assert(591*k+5000<799*k);
assert(20000*(4*k+10)+20*k<=17000*19*k/4);
assert(406500*k>4500000);
assert(224775*k>4500000);
assert(319*k>60*k+1000);C.balancedMargins++;
}
for(let t of [1,2])for(let q of [1,2])for(let r of [1,2]){
if(t*q%3===1||t*r%3===1)continue;
const d=t*(q+r)%3;
assert(d===1&&q*r%3===1);
for(let u of [1,2]){assert((u+d)%3!==q*r%3);C.mod3++;}
}
return C;
}
console.log(JSON.stringify(replay()));
```
