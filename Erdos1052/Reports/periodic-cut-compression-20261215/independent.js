// Independent exact cross-multiplication, no rational library.
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
function words(d){if(!d)return [[]];return words(d-1).flatMap(w=>[2n,4n,6n,10n].map(x=>[...w,x]));}
function fac(n){let m=new Map();for(let p=2n;p*p<=n;p++){while(n%p===0n){m.set(p,(m.get(p)||0n)+1n);n/=p;}}if(n>1n)m.set(n,1n);return m;}
function val(n,p){let k=0n;while(n%p===0n){n/=p;k++;}return k;}
let cnt=[0,0,0];
for(let d=1;d<=3;d++)for(let w of words(d)){
 let M=1n,C=0n;for(let a of w){M*=a;C=a*C+1n;}let A=M-1n;if(!(C>0n&&C<=A))throw Error('beta');
 for(let t of [3n,7n,11n,19n,31n]){
  let ps=[t];for(let n=1;n<=3*d+2;n++){
   ps.push(w[(n-1)%d]*ps[n-1]-1n);if(n<d)continue;
   let k=Math.floor(n/d),v=ps[d],u=ps[k*d],N=1n,Q=1n;
   for(let i=d;i<=k*d;i++){N*=ps[i]+1n;Q*=ps[i];}
   let fr=[[A*(v+1n),A*v-C,v],[A*u-C,A*u,u]];
   if(N*fr[0][1]*fr[1][1]!==Q*fr[0][0]*fr[1][0])throw Error('compression');
   for(let [a,b,x] of fr){let h=a>b?a:b;let delta=a>b?a-b:b-a;if(!(2n*a>=b&&a<=3n*b&&delta*x<=4n*b&&h<=(x+1n)**BigInt(d+1)))throw Error('height');}
   cnt[0]++;
  }
 }
 for(let v of [3n,7n,11n,19n,31n,43n])if(gcd(M,v)===1n){let x=0n,seen=new Set();do{if(seen.has(x))throw Error('cycle');seen.add(x);for(let a of w)x=((a*x-1n)%v+v)%v;}while(x!==0n);if(BigInt(seen.size)>v)throw Error('period');cnt[1]++;}
}
for(let n of [6n,60n,90n,87360n,146361946186458562560000n]){
 let f=fac(n),S=[...f.keys()].filter(p=>p===2n||f.get(p)>1n),P=[...f.keys()].filter(p=>!S.includes(p)),own=new Map();
 // Bottom-up owner lookup, independent of the top-down stack in Python.
 for(let p of [...P].sort((a,b)=>a>b?-1:1)){
   let src=S.filter(q=>(q**f.get(q)+1n)%p===0n),par=P.filter(q=>(q+1n)%p===0n);
   if(src.length+par.length!==1)throw Error('supplier');
   own.set(p,src.length?src[0]:own.get(par[0]));if(own.get(p)===undefined)throw Error('owner');
 }
 for(let mask=1;mask<(1<<S.length);mask++){
  let I=S.filter((_,i)=>mask>>i&1),N=1n,Q=1n,a=I.includes(2n)?2n:1n,b=1n;
  for(let q of I){N*=q**f.get(q)+1n;Q*=q**f.get(q);for(let p of P)if(own.get(p)===q){N*=p+1n;Q*=p;}}
  for(let r of S)for(let q of S){if(I.includes(q)===I.includes(r))continue;let c=val(q**f.get(q)+1n,r);for(let p of P)if(own.get(p)===q)c+=val(p+1n,r);if(I.includes(q))a*=r**c;else b*=r**c;}
  if(N*b!==Q*a)throw Error('cut');if(I.length<S.length&&!(a>b&&a<2n*b))throw Error('proper cut');cnt[2]++;
 }
}
console.log('compression,height',cnt[0], 'affine return',cnt[1], 'actual source cuts',cnt[2]);console.log('PASS arithmetic regression only');
