// Inherited finite residue certificate, independent direct intercept/set implementation.
const M=60060,P=15015;
function gcd(a,b){a=Math.abs(a);while(b)[a,b]=[b,a%b];return a}
function pow2(n,p){let x=2,r=1;while(n){if(n%2)r=r*x%p;x=x*x%p;n=Math.floor(n/2)}return r}
function vals(m,t){
 if(gcd(m+t,P)!=1)return new Set();
 let out=new Set();
 for(let mask=0;mask<(1<<(8-t));mask++){
  let seq=[t];for(let i=t+1;i<=8;i++)if(mask>>(i-t-1)&1)seq.push(i);
  if(seq.slice(1).some((z,i)=>(z-seq[i])%2===0))continue;
  if(seq.some((z,j)=>gcd(pow2(m+z,P)-seq.slice(0,j+1).reduce((s,i)=>s+2**(z-i),0),P)!=1))continue;
  out.add(seq.reduce((s,z)=>s+2**(8-z),0));
 }
 return out;
}
function main(){
 let n=0,k=0,mx=0;
 for(let m=0;m<M;m+=4){
  if(m%3!=1||![0,2,3].includes(m%5))continue;n++;
  let s=vals(m,1);if(!s.size)continue;k++;
  for(let t of [3,5,7]){let v=vals(m,t);v.add(0);let w=new Set();for(let a of s)for(let b of v)if(a+b<256)w.add(a+b);s=w}
  mx=Math.max(mx,...s);
 }
 if(n!=3003||k!=2160||mx!=250)throw Error('screen failed');
 return {M,n,k,mx};
}
console.log(JSON.stringify(main()));
