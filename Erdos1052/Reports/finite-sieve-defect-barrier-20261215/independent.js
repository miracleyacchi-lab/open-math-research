// Independent endpoint arithmetic: use actual integer labels, no Fraction/x-state.
const mul=(a,b)=>[a[0]*b[0],a[1]*b[1]], cmp=(a,b)=>a[0]*b[1]-b[0]*a[1];
const Q=15n,B=32n,k=Number(2n*B+1n),p0=Array.from({length:k},(_,i)=>(1n<<BigInt(9+4*i))-1n);
let st=p0.map(p=>[p,1n]);
function advance([p,M],m){return [m*p-1n,M*m]}
let pre=0;
for(let i=0;i<k;i++)while(st[i][0]<p0[k-1]){st[i]=advance(st[i],2n);pre++}
function bounds(states){let l=[1n,1n],u=[1n,1n];for(let i=0;i<k;i++){let [p,M]=states[i],a=(p0[i]+1n)*M;l=mul(l,[a*(B-1n),(B-1n)*p-1n]);u=mul(u,[a,p-1n]);if(p%Q!==1n||(p+1n)%Q!==2n)throw Error('sieve')};return [l,u]}
let [lo,hi]=bounds(st),target=[lo[0]*hi[1]+hi[0]*lo[1],2n*lo[1]*hi[1]];
for(let j=0;j<30;j++){
 let i=0;for(let h=1;h<k;h++)if(st[h][0]<st[i][0])i=h;
 let a=st.slice(),b=st.slice();a[i]=advance(st[i],B);b[i]=advance(st[i],2n);
 let [al,au]=bounds(a),[bl,bu]=bounds(b);
 if(cmp(au,bl)<0n||cmp(al,lo)!==0n||cmp(bu,hi)!==0n)throw Error('interval gap');
 if(cmp(target,al)>=0n&&cmp(target,au)<=0n){st=a;lo=al;hi=au}else if(cmp(target,bl)>=0n&&cmp(target,bu)<=0n){st=b;lo=bl;hi=bu}else throw Error('target lost');
}
console.log('independent exact interval Q=15:',pre,'prebalance, 30 steps');
// Reconstruct ordinary-child closure by factoring p+1, not by input adjacency.
const P=[3,7,13,19,31,61,151,43],S=[2,5,11];let count=0;
function fac(n){let out=[];for(let d=2;d*d<=n;d++)while(n%d===0){out.push(d);n/=d}if(n>1)out.push(n);return out}
for(const has3 of [false,true]){
 for(let mask=1;mask<1<<P.length;mask++){
  let C=P.filter((_,i)=>mask>>i&1);if(C.includes(3)!==has3)continue;
  let f=C.flatMap(p=>fac(p+1));let ordinary=f.filter(r=>!S.includes(r));if(ordinary.some(r=>!C.includes(r)))continue;
  if(f.filter(r=>r===2).length<2||!f.includes(5)||!f.includes(11))continue;
  let D=C.filter(p=>!ordinary.includes(p)).reduce((a,p)=>a*BigInt(p),1n),M=f.filter(r=>S.includes(r)).reduce((a,r)=>a*BigInt(r),1n);
  let E=D-M/2n;if(E<=0n)continue;
  let A=C.reduce((a,p)=>a*BigInt(p+1),1n),V=C.reduce((a,p)=>a*BigInt(p),1n);
  if(A*D!==V*M||E%2n===0n||E%5n===0n||E%11n===0n)throw Error('balance');
  let residue=has3?(C.length%2?1n:2n):(C.length%2?0n:2n);if(E%3n!==residue)throw Error('parity');
  if(!has3||C.length%2===0){if(!fac(Number(E)).some(r=>!P.includes(r)&&!S.includes(r)))throw Error('outside prime')}
  count++;
 }
}
console.log('independent closed-prefix controls',count);
