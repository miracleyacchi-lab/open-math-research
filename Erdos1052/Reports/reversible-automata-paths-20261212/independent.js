// Independent direct automaton evaluation and determinant checks; finite arithmetic only.
const counts={blocks:0,prefixes:0,injectivity:0,cycles:0};
const seq=n=>Array.from({length:n},(_,i)=>i);
function perms(a){if(!a.length)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(v=>[x,...v]));}
function st(q,n,d0,d1){const s=n.toString(2);for(let i=0;i<s.length;i++)q=(s[i]==='0'?d0:d1)[q];return q;}
function word(q,n,k,d0,d1){for(let i=k-1;i>=0;i--)q=((n>>i)&1?d1:d0)[q];return q;}
function val(a,b){return a.reduce((v,c)=>v*b+BigInt(c),0n);}
for(const D of [2,3])for(const d0 of perms(seq(D)).filter(x=>x[0]===0))for(const d1 of perms(seq(D)))for(const mask of seq(2**D)){
 const out=seq(D).map(i=>(mask>>i)&1);let t=1;while(st(0,t,d0,d1)!==0)t=2*t+1;
 for(const b of [2n,4n,6n,10n])for(let k=1;k<=4;k++){
  const len=2**k,B=b**BigInt(len);
  const F=seq(D).map(q=>val(seq(len).map(n=>out[word(q,n,k,d0,d1)]),b));
  for(const q of seq(D)){
   const full=val(seq(2*len).map(n=>out[word(q,n,k+1,d0,d1)]),b);
   if(full!==B*F[d0[q]]+F[d1[q]])throw Error('block');
  }counts.blocks++;
  for(const r of seq(Math.min(4,len))){
   const H=t*len+r;
   const a=val(seq(H+1).map(n=>out[st(0,n,d0,d1)]),b);
   const V=val(seq(r+1).map(n=>out[st(0,n,d0,d1)]),b);
   let v=V;
   for(const i of seq(t))v+=F[st(0,i,d0,d1)]*b**BigInt(r+1+(t-1-i)*len);
   if(a!==v)throw Error('prefix');counts.prefixes++;
  }
 }
}
function isPrime(n){if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true;}
function order(x,p){let v=x,k=1;while(v!==1){v=v*x%p;k++;}return k;}
function mod(x,p){return ((x%p)+p)%p;}
for(let p=5;p<60;p++)if(isPrime(p))for(const b of [2,4,6,10])if(b%p){
 const B=b*b%p,o=order(B,p);if(o%2===0||o<=2)continue;
 for(const d0 of perms([0,1]))for(const d1 of perms([0,1])){
  const M=seq(2).map(i=>seq(2).map(j=>B*Number(d0[i]===j)+Number(d1[i]===j)));
  if(mod(M[0][0]*M[1][1]-M[0][1]*M[1][0],p)===0)throw Error('singular');counts.injectivity++;
  let v=B,x=d0.map((q,i)=>(b*q+d1[i])%p);const v0=v,x0=[...x];
  let steps=0;do{const y=x.map((_,i)=>(v*x[d0[i]]+x[d1[i]])%p);v=v*v%p;x=y;steps++;if(steps>p*p*o)throw Error('nonreturn');}while(v!==v0||x[0]!==x0[0]||x[1]!==x0[1]);counts.cycles++;
 }
}
console.log(JSON.stringify(counts));
