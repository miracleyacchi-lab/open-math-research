// Independent exact BigInt arithmetic; cyclotomic polynomials by integer division.
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
const abs=a=>a<0n?-a:a;
function f(a,b=1n){if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
const mul=(x,y)=>f(x[0]*y[0],x[1]*y[1]);
const div=(x,y)=>f(x[0]*y[1],x[1]*y[0]);
const sub=(x,y)=>f(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
const le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
const af=x=>[abs(x[0]),x[1]];
const pow=(x,e)=>f(x[0]**BigInt(e),x[1]**BigInt(e));
const check=x=>{if(!x)throw Error('check failed')};
function fac(n){let a=[];for(let p=2;p*p<=n;p++){let e=0;while(n%p===0){n/=p;e++}if(e)a.push([p,e])}if(n>1)a.push([n,1]);return a}
const ds=n=>Array.from({length:n},(_,i)=>i+1).filter(i=>n%i===0);
const mu=n=>{let a=fac(n);return a.some(x=>x[1]>1)?0:(a.length%2?-1:1)};
const phi=n=>fac(n).reduce((v,[p])=>v/p*(p-1),n);
let count=0;
for(const q of [3n,5n,7n,11n])for(const G of [1,2,4]){
 let Q={};for(let k=1;k<=35;k+=2){
  let z=q**BigInt(G*k)+1n;for(const j of ds(k))if(j<k){check(z%Q[j]===0n);z/=Q[j]}Q[k]=z;
  let rad=fac(k).reduce((a,[p])=>a*p,1), m=G*k/rad, x=q**BigInt(m), F=f(z,q**BigInt(G*phi(k))), E=f(1n);
  for(const s of ds(rad)){let a=x**BigInt(s), b=f(a+1n,a);E=mul(E,mu(rad/s)===1?b:div(f(1n),b));}
  check(sub(F,E)[0]===0n);check(le(af(sub(F,f(1n))),f(2n,x)));check(le(f(1n,2n),F)&&le(F,f(2n)));
  if(k>1){let r=fac(k)[0][0],b=f(x+1n,x),T=div(F,mu(rad)===1?b:div(f(1n),b));check(le(af(sub(T,f(1n))),f(2n,x**BigInt(r))));}
  count++;
 }
}
console.log('PACKET_IDENTITIES',count);
let total=0,anch=0;const P=[3n,7n,11n,13n,17n,19n,23n];
for(let mask=0;mask<128;mask++){
 let ps=P.filter((_,i)=>mask&(1<<i)),n=ps.length;if(n>4)continue;
 let F=ps.reduce((a,p)=>mul(a,f(p+1n,p)),f(1n));if(le(f(2n),F))continue;
 for(let H=Math.max(1,n);H<Math.max(1,n)+3;H++)for(let j=0;j<=H;j++){
  let R=f(2n**BigInt(H),5n**BigInt(j));let D=R[1],C=4n*BigInt(H)*D;check(le(f(1n,2n*D*C**(2n**BigInt(H)-1n)),af(sub(F,R))));total++;
  for(let m=1;m<=3;m++){
   let b=5n**BigInt(m),z=BigInt(fac(Number(b+1n)).find(([p])=>p!==2)[0]);if(ps.some(p=>p%z===0n||(p+1n)%z===0n))continue;
   for(const eta of [-1,1]){let B=f(b+1n,b),T=mul(R,eta===1?B:div(f(1n),B));D=T[1];C=4n*BigInt(H)*D;check(le(f(1n,2n*D*C**(2n**BigInt(H)-1n)),af(sub(F,T))));anch++;}
  }
 }
}
console.log('RATIONAL_GAP',total,'ANCHOR_GAP',anch);
for(let H=1n;H<=100n;H++)check(2n*H+3n<=2n**(H+2n)&&2n*H+5n<=2n**(H+3n));console.log('CONSTANTS',100);
