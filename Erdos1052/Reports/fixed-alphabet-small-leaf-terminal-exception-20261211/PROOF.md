# Effective fixed-alphabet packet escape and terminal exceptional-row constraints (2026-12-11 JST)

Status M/C/O: mathematical proof using published unconditional logarithmic-form estimates, exact arithmetic regressions; neither original H2 nor its official children solved. Shared ledger blob cf8c2045cb2be85975f9c9df36b09ffc7059eaad read through repeated-successor-rank. Exact official R3 parent/R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 / f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread unchanged. Public original problem and Left to Solve open; individual H2/R2.H1/R2.H2 pages unavailable. Full historical reproof, complete official reduction tree/lease audit and worldwide priority not established.

Credit ../simple-arm-residue-high-dyadic-20261211/PROOF.md (8f2b360), ../sparse-trinomial-mass-20261211/PROOF.md for pure-arm modular returns, ../exceptional-edge-order-events-20261209/PROOF.md for unit paths, ../leaf-order-cap-20261203/README.md for previous prime-power leaf-only/child-product order arguments, ../five-packet-density-20261209/PROOF.md for normalized packet methods. New scope: a low-height leaf in an arbitrary actual packet (no assumption of all-simple trees), a simultaneous real/p-adic argument uniform over dyadic scale and arbitrary multiplicities from a fixed exponent-prime alphabet, and exact topmost exceptional-row child-return constraints. No reliance on an assumed global bound for leaf/exception counts.

## 1. Exact domain
Let E be (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_P p, a,e positive, P distinct ordinary odd primes other than5. Each ordinary prime receives one unique supply. Put e=b*u, b=2^s, u odd. For d|u write N=b*d, R=rad(d) (rad(1)=1), m=N/R, D=b*phi(d), Q_d=Phi_(2d)(5^b), c=[d=1]. The product of ordinary true roots of this packet is Q_d/2^c. Their ordinary factors are distinct and disjoint across packets. Every such root p has ord_p(5)=2N: otherwise the same p is a factor of some smaller 5^(b*d')+1 and a separate packet, violating squarefree ordinary supply. Thus 2N|p-1.

Let F be the product (1+1/p) over the COMPLETE ordinary descendant forest of this packet. F<2 by E. Sum h_p=v2(p+1) and w_p=v5(p+1) over it as H,W. Exact cancellation yields 2^(H+c)5^W=Q_d F. In particular H+c>0. Set l=ceil(log2(8N))>=3 and T=10^11*l.

## 2. Small-leaf theorem for arbitrary actual packet
If m>=T, the complete packet contains a leaf x=2^h5^w-1, h>=1,w>=0, h+w<T. No restriction on depth, arity, number of roots or exceptions.

Proof. From the Möbius product of 5^(b*r)+1, r|d, with mu(d/r)!=0 only for r>=d/R, obtain
  |ln(Q_d/5^D)| <= sum_{r>=d/R}5^(-br) < 2*5^(-m).
For d=1 this is the same single plus factor. Define G=2^(H+c)5^(W-D)-1 !=0 by unique rational prime valuations. Since Q_d<=5^N+1 and F<2, max(H+c,|W-D|)<=4N+4<=8N. The rational two-logarithm Matveev bound (Evertse lecture Theorem 5.4, p.59; original Matveev2000 DOI10.1070/IM2000v064n06ABEH000314) gives log|G| > -10^10*(1+ln(8N)) >= -2*10^10*l; the safe coefficient follows from (e/2)*2^4.5*30^5*max(1,ln2)*max(1,ln5)<10^10. Thus |G|>2^(-4*10^10*l), using ln2>1/2. Here 0<1+G=Q_d F/5^D<4. By the mean-value theorem, |ln(1+G)|>=|G|/4. Hence ln F>=|ln(1+G)|-|ln(Q_d/5^D)| > 2^(-4*10^10*l-3) if m>=T.

Partition each complete tree into upward paths by selecting one child at every nonleaf. Every path starts at an actual leaf. Along any path p_(i+1)-1>=2(p_i-1), so sum 1/p_i<=2/(x-1). For x=2^h5^w-1, h+w>=2, the latter <=4*2^(-(h+w)). Distinct leaves give distinct pairs (h,w), at most n pairs with h+w=n. If all leaves have h+w>=T, ln F<=sum_{n>=T}4*n*2^-n=8(T+1)2^-T<=2^(-T/2), contradiction since T/2>4*10^10*l+3. This is an infinite geometric tail, not numerical extrapolation.

## 3. When the low-height leaf belongs to a simple tree
A simple tree is a single leaf x=2^h5^w-1 and a chain p_i=1+2^i(x-1), i=0..t, with root p_t. Since 2bd|p_t-1, we get d|2^(h-1)5^w-1. The latter number is positive (h=1,w=0 would give x=1).

For every q^j||d, q odd:
  j <= 10^11*q*(1+ln T).
For q!=5 and two nonzero exponents use Yu's q-adic logarithmic form bound (Evertse, Linear forms in logarithms I, Theorem4, p.3, explicit rational specialization D=1,n=2). With B=max(3,h-1,w)<=T, log A_i=max(h(2 or 5),ln q)<=2 ln q, and ln q>1, coefficient <=12*18^6*6*4*q/ln q<10^11 q. If either exponent vanishes use LTE with v_q(base^(q-1)-1)<=2q. If q=5, w>0 is impossible by divisibility, and LTE for base2 suffices. No assertion of this bound for moving q with constant independent of q.

In particular for fixed S, put C_S=10^11 sum_{q in S} q ceil(log2 q). For the S-supported part d_S of d (not requiring d wholly supported on S), log2 d_S<=C_S(1+ln T). This is necessary whenever ANY low-height leaf belongs to a simple root tree. If the inequality fails, every low-height leaf is in a non-simple tree. Similar necessity holds for each fixed prime-power factor regardless of other primes in d.

For the dyadic part s>=512, rederive the two necessary alternatives from the earlier simple-arm proof. If w>0, mod5 gives p_i=1-2^(i+1), so t<=2. If h>=2 then v2(p_t-1)=t+1, forcing t>=s, contradiction. Thus h=1. By LTE and quadratic reciprocity, t=0 implies v2(w)>=s-1; t=1,2 implies s=t+2+v2(w). Therefore w>=2^(s-4). If w=0, h>=2, t>=s. Write k0=v2(h-1); Fermat divisor 2^(2^k0)+1 divides both labels at indices 2^(k0+1)-2 and 2^(k0+2)-2, so t<4*2^k0-2. For each prime r with 2 primitive modulo r, if t+1>=2(r-1) then r-1|h-1 (otherwise two labels hit zero mod r). The 20 checked primes in the predecessor report, max179, have lcm of odd parts of r-1 equal M=416011035763548225. As s>=512, h-1>=M*2^k0>Ms/4. Thus for a low-height simple leaf with s>=512,
  either Ms/4 < T or 2^(s-4) < T.
These use exact primality/unique labels; no Artin primitive-root conjecture.

## 4. Main effective theorem
For every fixed finite odd-prime alphabet S there is an explicit N0(S) so that any actual packet with d supported on S and N>N0 contains a low-height leaf (h+w<T) whose entire root tree is NON-simple.

Define D_S=sum_{q in S}ceil(log2 q), C_S as above, and choose the least integer k>=10 with
  2^(k-1) >= max(4+C_S*(39+k), D_S).
Put N0=2^(2^k-4). This astronomical threshold is a safe bound, not an estimate of smallest possible solution. If N>N0, l>=2^k. In fact l can equal 2^k when N lies below 2^(2^k-3); this is covered. Let j=floor(log2 l)>=k. Then 1+ln T<39+j since 10^11<2^37. The defining inequality persists for every j>=k by doubling. Also log2 R<=D_S<=l/2 and log2 N>l-4, hence m>2^(l/2-4)>=T for l>=1024. Section2 yields a small leaf. If its tree were simple, section3 gives 4+log2 d<=4+C_S(39+j)<=2^(j-1)<=l/2. As l<log2 N+4 unless exact boundary (weak inequality suffices), s=log2 N-log2 d>=l/2. Thus s>=512. For pure seed h-1>Ms/4>=M*l/8>T. For mixed seed w>=2^(s-4)>=2^(l/2-4)>=T. Both contradict small height. This proves the theorem. It permits arbitrary other primes in u outside d, arbitrary a, and arbitrary other packet structures.

Corollary: for fixed S and d|u_S, where u_S is the S-part of u, every bd>N0(S) needs a DIFFERENT non-simple root tree containing a low-height leaf. Thus C5>=#{d|u_S: bd>N0(S)} and L+K>=R5+C5, where R5 is the number of all ordinary true five-roots, L actual total leaves, K actual official internal m!=2 count. This is a genuine lower bound; it does not assert a uniform upper bound. At fixed q, exponent v_q(e) <= C5+floor(log_q N0({q})), using each prime-power packet. In particular with b<=4, if u has fixed prime support and all five-source root trees simple, e bounded; no claim that this alone bounds a. If C5 bounded and support fixed, odd part bounded, but b may still diverge in the sibling.

## 5. Terminal exceptional vertex: exact additional local constraint
In any non-simple root tree, descend from the true root through its maximal unary multiplier-2 suffix. Let x be its bottom (the topmost internal non-regular vertex), t>=0 the number of edges in suffix, p=1+2^t(x-1) the true root. Since tree is non-simple, x is internal, and either its child count >=2 or its multiplier m_x=2^h5^w differs from 2. Put J=prod of its actual ordinary children. Then
  2d|x-1, v2(x-1)+t>=s+1.
For EVERY child r|x+1, the suffix label at i=ord_r(2)-1 would be divisible by r, smaller child r<x, impossible. Thus
  t+1<ord_r(2)<=r-1, so t<=r-3.
Similarly if w>0 the forbidden prime5 gives t<=2. If h>=2 then v2(x-1)=1, t>=s, and every child >=s+3. If h=1 then 2^max(0,s-t)|5^w J-1, so
  5^w J >= 1+2^max(0,s-t).
In particular if r<=s+2 for any child, h=1; either w>0, or x has >=2 children and J>=1+2^(s-r+3). If s>=3 and w>0 then h=1 and 5^w J>=1+2^(s-2). Consequently for any B,J0 fixed, a topmost exceptional vertex with a child <=B and J<=J0 MUST be charged (w>0) once s>=3 and 2^(s-B+3)>=J0 and s>=B-2. Then w>=(s-2)log_5 2 - log_5 J0. No assumption on descendants of those children. This rules out small-child, bounded-product, uncharged first forks in high dyadic layers; it does not force those premises on all non-simple trees. For the root tree supplied by section4, x itself >=2d+1, with the small leaf somewhere below it. Disjoint packets force distinct x. The low-leaf assertion does NOT imply an immediate child of x is small.

## 6. Sources and verification
Original: https://www.erdosproblems.com/1052 ; https://lefttosolve.com/p/Erdos1052.erdos_1052 . Exact R2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean . 
Matveev and Yu rational forms checked against https://pub.math.leidenuniv.nl/~evertsejh/dio12-5.pdf Theorems5.4,5.16 (printed pp59,74, both page images inspected), and https://pub.math.leidenuniv.nl/~evertsejh/linearforms.pdf Theorem4 p3 (page image inspected). Yu reference: p-adic logarithmic forms and group varieties I, J. reine angew. Math. 502 (1998),29–92. Real coefficient 10^10 and q-adic 10^11 q conservative, verified as above.

Working-container Python check.py ran twice byte-identically (SHA256 9c2d50bfec4bc63e3e61e03dcd295f5330e22f8ae592a9a53e52ec361cba81f7; stdout d91e783c0974e382183308955fb9775f7630a83321834d9d01904188d196cacd). Results: 7 alphabet thresholds, 20 primitive roots, 99 exact geometric tail identities, all five known UPN balance checks (3 true five-roots in applicable exact single-five data), 41 simple prime-path controls/21 even-order cases, 480 synthetic child-return controls, 259 genuine LOCAL non-simple prime-tree/root controls (142 branching,81 charged,19 uncharged small-child cases),414 child-return and259 exact leaf-tail controls. DFS and BFS closure checks agreed. Local fixtures are not claimed extendible to a global exact balance or literal H2 solutions. The following independent JS BigInt replay ran twice identically, and checks the numerical constants, threshold persistence and elementary modular/tail identities (not the transcendence theorems). No Lean/kernel/axiom/official checker/submission. No official closure or universal a/e/L/K cap. New standalone small report avoids concurrent rewrite of massive historical ledger; single text addition checked against storage size budget; actual checkout storage-guard script not executed.


Replay output:
```json
{
  "primitive": 20,
  "M": "416011035763548225",
  "thresholds": [
    {
      "S": [],
      "k": 10,
      "log2Ncap": "1020"
    },
    {
      "S": [
        3
      ],
      "k": 47,
      "log2Ncap": "140737488355324"
    },
    {
      "S": [
        5
      ],
      "k": 48,
      "log2Ncap": "281474976710652"
    },
    {
      "S": [
        61
      ],
      "k": 53,
      "log2Ncap": "9007199254740988"
    },
    {
      "S": [
        73,
        97
      ],
      "k": 55,
      "log2Ncap": "36028797018963964"
    },
    {
      "S": [
        61,
        73,
        97
      ],
      "k": 55,
      "log2Ncap": "36028797018963964"
    },
    {
      "S": [
        3,
        5,
        7,
        13,
        19,
        31,
        37,
        61
      ],
      "k": 54,
      "log2Ncap": "18014398509481980"
    }
  ],
  "bands": 224,
  "tail": 99,
  "returns": 480
}
```

```js
function replay(){
 const check=(x)=>{if(!x)throw Error("exact check failed")};
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 function lcm(a,b){return a/gcd(a,b)*b}
 function pow(a,b,m){let r=1n;while(b){if(b&1n)r=r*a%m;a=a*a%m;b>>=1n}return r}
 function prime(p){for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>1}
 const P=[3,5,11,13,19,29,37,53,59,61,67,83,101,107,131,139,149,163,173,179];
 let M=1n,primitive=0;
 for(const r of P){check(prime(r));let R=BigInt(r),v=1n,set=new Set();for(let i=0;i<r-1;i++){set.add(v);v=v*2n%R}check(set.size===r-1);primitive++;let u=BigInt(r-1);while(!(u&1n))u>>=1n;M=lcm(M,u)}
 check(M===416011035763548225n&&M>8n*10n**11n);
 check(12n*18n**6n*6n*4n<10n**11n);
 check(14n*30n**5n*32n*2n<100000000000n);
 check(2n**508n>10n**11n*1025n);
 let thresholds=[],bands=0;
 for(const S of [[],[3],[5],[61],[73,97],[61,73,97],[3,5,7,13,19,31,37,61]]){
  const d=S.reduce((z,q)=>z+BigInt(Math.ceil(Math.log2(q))),0n),c=10n**11n*S.reduce((z,q)=>z+BigInt(q)*BigInt(Math.ceil(Math.log2(q))),0n);
  let k=10n;while(2n**(k-1n)<4n+c*(39n+k)||2n**(k-1n)<d)k++;
  thresholds.push({S,k:Number(k),log2Ncap:(2n**k-4n).toString()});
  for(let j=k;j<k+32n;j++){check(2n**(j-1n)>=4n+c*(39n+j)&&2n**(j-1n)>=d);check(10n**11n*2n**(j+1n)<2n**(38n+j));bands++}
 }
 let tail=0;
 for(let T=2;T<=100;T++){let n=T+70,p=0n;for(let j=T;j<n;j++)p+=4n*BigInt(j)*2n**BigInt(n-j);check(p+8n*BigInt(n+1)===8n*BigInt(T+1)*2n**BigInt(n-T));tail++}
 let returns=0;
 for(let r=3;r<100;r+=2){if(!prime(r))continue;let R=BigInt(r),k=1n;while(pow(2n,k,R)!==1n)k++;
 for(let c=2n;c<=40n;c+=2n){const x=R*c-1n;for(let i=0n;i<k;i++){const y=(1n+pow(2n,i,R)*(x-1n))%R;check((y===0n)===(i===k-1n))}returns++}
 }
 return {primitive,M:M.toString(),thresholds,bands,tail,returns};
}
console.log(replay());
```
