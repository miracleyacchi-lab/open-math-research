'use strict';
const assert=(b)=>{if(!b)throw Error('assertion')};
const primes=(n)=>{const s=new Uint8Array(n+1);const p=[];for(let i=2;i<=n;i++){if(s[i])continue;p.push(i);for(let j=i*i;j<=n;j+=i)s[j]=1}return p};
const pp=primes(300);
let tests=0;
for(const p of pp.filter(p=>p>2)){
 let t=1,r=2%p;while(r!==1){r=r*2%p;t++};assert(t<=p-1);
 let a=BigInt(p); for(let k=0;k<t;k++)a=2n*a-1n;
 assert(a>BigInt(p)&&a%BigInt(p)===0n);tests++;
}
console.log('regular chain terminal congruence:',tests,'PASS');
let ct=0,wt=0;
for(let b=2;b<42;b+=2)for(let mask=1;mask<32;mask++){
 const a=[2,3,5,7,11].filter((_,i)=>mask>>i&1);if(a.length>3)continue;
 const d=a.reduce((v,p)=>v*p,1);let c=0;
 for(let u=0;u<d;u++){if(u*(b*u-1)%d===0)c++}
 let v=a.reduce((v,p)=>v*(b%p===0?1:2),1);assert(c===v&&3**a.length*c<=d**3);ct++;
}
console.log('CRT sieve residue/error certificates:',ct,'PASS');
for(let b=2;b<100;b+=2)for(let p of [2,3,5,7,11]){
 const k=b%p===0?1:2;
 // compare p/(p-k) to (p/(p-1))^2 with correction when p|b
 const l=BigInt(p*(p-1)**2*(b%p===0?p:1));
 const r=BigInt(p*p*(p-k)*(b%p===0?p-1:1));assert(l>=r);wt++;
}
console.log('Euler local comparison:',wt,'PASS');
for(const C of [12n,25n,37n,110n]){let B=1n;for(let j=0;j<5;j++){assert(B===(8n*C)**(3n**BigInt(j)-1n));B=(8n*C)**2n*B**3n}}
console.log('explicit recurrence: 20 PASS');
const ns=[6n,60n,90n,87360n,146361946186458562560000n];
for(let n of ns){let t=n,fs=[];for(let p of pp.concat([313])){let q=BigInt(p),e=0;while(t%q===0n){t/=q;e++}if(e)fs.push([q,e]);}assert(t===1n);
 let sig=1n;for(let [p,e] of fs)sig*=p**BigInt(e)+1n;assert(sig===2n*n);
 const P=fs.filter(([p,e])=>p!==2n&&e===1).map(([p])=>p);
 const child=(p)=>P.filter(c=>(p+1n)%c===0n);const mul=p=>child(p).reduce((x,c)=>x/c,p+1n);
 const anchor=p=>{let ch=child(p);while(ch.length===1&&mul(p)===2n){p=ch[0];ch=child(p)}return p};
 const A=P.filter(p=>anchor(p)===p);for(let p of A)assert(BigInt(P.filter(c=>anchor(c)===p).length)<=p-1n);
 const xs=fs.filter(([p])=>p!==2n).map(([p,e])=>p**BigInt(e)).sort((x,y)=>x<y?-1:1);
 let R=1n,N=1n;for(let x of xs){assert(2n*R-N>=1n);R*=x;N*=x+1n}assert(2n*R-N>=1n);
 for(let U of xs){let r=fs.filter(([p,e])=>p!==2n&&e>1&&p**BigInt(e)<=U).length;
  let L=P.filter(p=>p<=U&&child(p).length===0).length,K=P.filter(p=>p<=U&&child(p).length>0&&mul(p)!==2n).length;
  assert(A.filter(p=>p<=U).length+r<=r+2*L+K);
 }
}
console.log('known UPN forest/prefix/local counts: 5 PASS');console.log('ALL PASS');
