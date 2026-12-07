# Assigned square parent: odd-axis parity bridge and literal anchors

Target: `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`, not conditional on PR #169348. Upstream parent source blob `bc73a94c5ea4f7cc354ad490763be63b21276e26`. Write `R_a(m)=ceil(a*m*m/(a+2*m-2))`. The earlier [square-border proof](../assigned-square-parent-universal-border/PROOF.md), sections 1–3 and 5, supplies the width-two propagation and the odd grid witness; we use those results as stated, not the PR.

## A width-one bridge and its limitation

Let `1 <= l <= a`. Embed the old r points in the m-by-m block. Take the l new full points to be `(e_i, e_*, e_*)` for `1 <= i <= l`, with `*` the unique new coordinate on each long axis. Their x tangents cover the whole a-dimensional corner; their other tangents cover both arms in the first l slices. The residual border consists of two disjoint `(a-l) x m` arms. The old-point arms evaluate at the projections of `x_t tensor z_t` and `x_t tensor y_t`, respectively. If `r >= (a-l)*m`, each residual arm is spanned: for one witness, let the first `(a-l)*m` old triples enumerate the remaining slice index i and old index j with `(x,y,z)=(e_i,e_j,e_j)`. Surjectivity of this border matrix is a nonempty open condition on the old triples. The independent old-block witness is also a nonempty open condition there. Over C both hold at a common choice by irreducibility. Correct the old block after spanning the border. Thus, under the displayed count, Spans(a,m,m,r) implies Spans(a,m+1,m+1,r+l).

For this *old block fixed* border, even with arbitrary extra tails, a necessary condition is
`2*((a-l)*m-r) <= (a-l)*(l-1)`.
Indeed any full-rank witness could be taken in the open where the extra x vectors are independent and the two head coordinates of each extra point are nonzero. Rescale heads to 1 and put the extra x vectors at the first l coordinate axes. A border conormal has slices
`F_i(y,z) = y_* p_i(z') + z_* q_i(y') + c_i y_* z_*`.
The extra y/z tangents force these slices to vanish identically for the first l slices. In each remaining slice, the l extra x-arm equations are `c_i + p_i(Z_j) + q_i(Y_j)=0`. Eliminate c using the first j, leaving at most l-1 equations per remaining slice. Each old point gives at most one condition on all p and one on all q. The dimension lower bound for a possible conormal is then exactly the difference in the displayed inequality. This rules out direct expected-rank width-one entry to all five residual seed formats listed below, not other growth schemes. In particular, for even `a=2s >= 8` with the stable affine rank `R_a(m)=s*m-s*(s-1)+1` and `l=s`, it fails because `2(s*(s-1)-1)>s*(s-1)`.

### Cross-check of the sharp sufficiency construction

Put h=l-1. For even h, spend h/2 in each arm by using extra-tail differences equal to distinct coordinate vectors in the direct sum, leaving m-h/2 independent coordinates on both sides per slice. One old point per coordinate pair per slice suffices. If h is odd, use (h-1)/2 coordinate deletions in each arm and one coupled difference p(0)+q(0)=0. Write t=m-(h-1)/2 >= 2. In each surviving first-axis slice use t-2 old points to pair and kill all but one uncoupled coordinate of p and q, leaving (P_i,U_i,V_i) with p(0)=P_i and q(0)=-P_i. For a pair of slices i,j, three more points suffice: x=e_i extracts U_i,V_i; x=e_j extracts U_j,-P_j; x=e_i+e_j extracts P_i+P_j,V_i+V_j. The coordinate functionals on the two arms are obtained independently by y and z. If a slice remains unpaired, two points suffice. The total is ceil((a-l)*(2m-l+1)/2), matching the necessary bound above. The parity bridge uses only the simpler pure-corner specialization.

## Both parity tails for every odd a >= 7

Set `d=a-2`, `g=(a*d-1)/2`, and `M=d*g`. The earlier odd grid witness proves Spans(a,M,M,g^2). Here `M` is odd, `2M+d=a*d^2=C`, and `R_a(M)=g^2`. Using
`a*m*m/(2*m+d) = a*m/2 - a*d/4 + C/(4*(2*m+d))`,
the unrounded increase from M to M+1 is `a/2 - 1/(2*(C+2))`. Its ceiling is `l=(a+1)/2`, since the value at M is the integer g^2. Moreover `g-(a-l)*d=(d-1)/2 >= 0`, so `g^2 >= (a-l)*M` and the width-one bridge applies. For every `m>=M` the positive correction term in the identity is at most 1/4; the fractional part of the affine term is fixed by parity (3/4 for odd m, 1/4 for even m). Consequently `R_a(m+2)=R_a(m)+a` on both parity series from M onward. The previously proved width-two propagation closes every `m>=M` for every odd `a>=7`. The polynomial-grid step in the prior proof gives the exact finite coefficient bound `Fin(2*a*m*m+1)`. This does not address all pre-tail seeds for arbitrary a or the other parity for arbitrary even a. No Lean or official verification.

## Literal finite-field anchors

Below are deterministic ranks of the exact tangent matrix in the upstream definition, not of a relaxation. Integer lifts of the factors have values in {0,1,2}; a nonzero maximal minor modulo p proves surjectivity over C with those same bounded factors. With the prior width-two theorem the first eight anchors per axis cover all m=9..40 for a=9 and all m=10..35 for a=10. The prior grid anchors are (9,217) and (10,76). The uncovered width-two seeds with these witnesses are (9,41), (9,70), (10,36), (10,37), (10,77). The new odd bridge also covers all m>=217 for a=9 but leaves finite gaps below 217. No assertion on literature priority.

### Replay

Copy the code to `square-anchors.cjs` and run `node square-anchors.cjs`. It throws on any short rank. The linear 32-bit GF(2) generator is not a suitable generic candidate sampler at widths above 32; result columns are p,a,m,r,a*m*m,seed,rank,final generator state.

```js
const rank2 = (a,m,seed)=>{
 const n=a*m*m, r=Math.ceil(n/(a+2*m-2));const bits=Array.from({length:n},(_,i)=>1n<<BigInt(i));
 let state=seed>>>0;
 const vector=d=>Array.from({length:d},(_,i)=>i).filter(()=>{state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>31;});
 const basis=Array(n).fill(0n);
 let rank=0;
 const insert=col=>{while(col){const low=col&-col;const hex=low.toString(16);const pivot=4*(hex.length-1)+({1:0,2:1,4:2,8:3})[hex[0]];if(!basis[pivot]){basis[pivot]=col;rank++;return;}col^=basis[pivot];}};
 const addr=(i,j,k)=>bits[(i*m+j)*m+k];
 for(let h=0;h<r;h++){
  const x=vector(a),y=vector(m),z=vector(m);
  for(let i=0;i<a;i++){let col=0n;for(const j of y)for(const k of z)col|=addr(i,j,k);insert(col);}
  for(let j=0;j<m;j++){let col=0n;for(const i of x)for(const k of z)col|=addr(i,j,k);insert(col);}
  for(let k=0;k<m;k++){let col=0n;for(const i of x)for(const j of y)col|=addr(i,j,k);insert(col);}
 }
 return [a,m,r,n,seed,rank,state>>>0];
};
const rank3 = (a,m,seed)=>{
 const n=a*m*m,r=Math.ceil(n/(a+2*m-2)),bits=Array.from({length:n},(_,i)=>1n<<BigInt(i));
 let state=seed>>>0;
 const vector=d=>Array.from({length:d},()=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%3;});
 const bases=Array(n).fill(null);
 let rank=0;
 const insert=(one,two)=>{
  while(one||two){const both=one|two,low=both&-both,hex=low.toString(16),p=4*(hex.length-1)+({1:0,2:1,4:2,8:3})[hex[0]];
   const basis=bases[p], leading=Boolean(one&low);
   if(!basis){bases[p]=leading?[one,two,both]:[two,one,both];rank++;return;}
   const [u,v]=leading?[basis[1],basis[0]]:[basis[0],basis[1]];
   [one,two]=[(one&~basis[2])|(~both&u)|(two&v),(two&~basis[2])|(~both&v)|(one&u)];
  }
 };
 const addr=(i,j,k)=>bits[(i*m+j)*m+k];
 const add=(cols,i,j,k,v)=>{if(v)cols[v-1]|=addr(i,j,k);};
 for(let h=0;h<r;h++){
  const x=vector(a),y=vector(m),z=vector(m);
  for(let i=0;i<a;i++){let c=[0n,0n];for(let j=0;j<m;j++)for(let k=0;k<m;k++)add(c,i,j,k,y[j]*z[k]%3);insert(...c);}
  for(let j=0;j<m;j++){let c=[0n,0n];for(let i=0;i<a;i++)for(let k=0;k<m;k++)add(c,i,j,k,x[i]*z[k]%3);insert(...c);}
  for(let k=0;k<m;k++){let c=[0n,0n];for(let i=0;i<a;i++)for(let j=0;j<m;j++)add(c,i,j,k,x[i]*y[j]%3);insert(...c);}
 }
 return [a,m,r,n,seed,rank,state>>>0];
};

const cases = [[2,9,9,20261207,729],[2,9,10,20261207,900],[2,9,11,20261208,1089],[2,9,12,20261207,1296],[2,9,15,20261207,2025],[2,9,18,20261208,2916],[3,9,21,20261207,3969],[3,9,28,20261208,7056],[2,10,10,20261207,1000],[2,10,11,20261207,1210],[3,10,12,20261207,1440],[2,10,13,20261207,1690],[3,10,16,20261207,2560],[2,10,17,20261208,2890],[3,10,23,20261207,5290],[3,10,24,20261207,5760]];
for (const [prime, a, m, seed, expected] of cases) {
  const result = (prime === 2 ? rank2 : rank3)(a, m, seed);
  if (result[3] !== expected || result[5] !== expected) {
    throw new Error(JSON.stringify({ prime, a, m, seed, expected, result }));
  }
  console.log([prime, ...result]);
}
```

```text
[2,9,9,30,729,20261207,729,313235432]
[2,9,10,34,900,20261207,900,3881497949]
[2,9,11,38,1089,20261208,1089,1134371029]
[2,9,12,42,1296,20261207,1296,816857010]
[2,9,15,55,2025,20261207,2025,3026798888]
[2,9,18,68,2916,20261208,2916,213119457]
[3,9,21,81,3969,20261207,3969,1537754994]
[3,9,28,112,7056,20261208,7056,910806045]
[2,10,10,36,1000,20261207,1000,2343260871]
[2,10,11,41,1210,20261207,1210,1398607339]
[3,10,12,45,1440,20261207,1440,2077429105]
[2,10,13,50,1690,20261207,1690,531307622]
[3,10,16,64,2560,20261207,2560,3035921906]
[2,10,17,69,2890,20261208,2890,839811056]
[3,10,23,98,5290,20261207,5290,602543037]
[3,10,24,103,5760,20261207,5760,1859448130]
```
