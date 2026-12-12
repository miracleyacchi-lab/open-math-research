const assert=x=>{if(!x)throw Error('check failed')};
const C={path:0,tail:0,joint:0,cube:0,weight:0,digits:0,complexity:0};
function* words(a,n){if(!n){yield [];return}for(const x of a)for(const w of words(a,n-1))yield [x,...w]}
function enc(w){let P=0n,Q=1n;for(const m of w){P=m*P+1n;Q*=m}return [P,Q]}
function abs(x){return x<0n?-x:x}
for(let n=1;n<=5;n++)for(const w of words([2n,4n,10n],n)){
 const [P,Q]=enc(w);
 for(const s of [3n,7n,11n,25n]){
  let z=s,N=s+1n,D=s;for(const m of w){z=m*z-1n;N*=z+1n;D*=z}
  assert(z==s*Q-P && N*z==D*(s+1n)*Q);C.path++;
 }
 for(const m of [2n,4n,10n,100n]){const [p,q]=enc([...w,m,2n,4n,10n]);const d=p*Q-P*q;assert(d>0n&&d*m<=2n*q);C.tail++}
 for(const starts of [[3n,7n],[3n,7n,11n],[7n,11n,25n,49n]]){
  let coeff=[1n],target=1n,val=1n;
  for(const s of starts){let t=Array(coeff.length+1).fill(0n);coeff.forEach((v,i)=>{t[i]+=s*v;t[i+1]-=v});coeff=t;target*=s+1n;val*=s*Q-P}
  let sum=0n;for(let i=0;i<coeff.length;i++)sum+=coeff[i]*P**BigInt(i)*Q**BigInt(starts.length-i);
  assert(sum==val&&target>0n);C.joint++;
 }
}
for(let n=0;n<4;n++)for(const u of words([2n,10n],n))for(let k=1;k<=4;k++)for(const v of words([2n,4n,10n],k)){
 const [a,A]=enc(u),[b,B]=enc(v),Q=A*(B-1n),P=a*(B-1n)+b;
 for(const extra of [[2n],[10n,2n],[4n,4n,10n]]){const [p,q]=enc([...u,...v,...v,...v,...extra]);assert(abs(p*Q-P*q)*A*B**3n<=q*Q);C.cube++}
 let N=P*Q,smooth=1n;for(const r of [2n,5n])while(N%r==0n){smooth*=r;N/=r}assert(smooth%A==0n);C.weight++;
}
for(let n=1;n<=6;n++)for(const h of words([1,2,3],n)){
 const W=h.map(x=>'0'.repeat(x-1)+'1').join('');
 for(const b of [2n,4n,10n]){const [P,Q]=enc(h.map(x=>b**BigInt(x)));assert(P==[...W].reduce((v,x)=>b*v+BigInt(x),0n)&&Q==b**BigInt(W.length));C.digits++}
 for(let d=1;d<=W.length;d++){const blocks=new Set();for(let i=0;i+d<=W.length;i++)blocks.add(W.slice(i,i+d));for(let i=0;i+d<W.length;i++)assert(blocks.has(W.slice(i,i+d)));C.complexity++}
}
console.log(JSON.stringify(Object.fromEntries(Object.entries(C).sort())));
