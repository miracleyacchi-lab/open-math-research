'use strict';
const prime=n=>{if(n<2)return false;if(n%2===0)return n===2;for(let i=3;i*i<=n;i+=2)if(n%i===0)return false;return true};
const pow=(x,n,m)=>{let y=1n;x%=m;for(;n;n=Math.floor(n/2),x=x*x%m)if(n%2)y=y*x%m;return y};
const modQ=(x,q,j,m)=>{let y=pow(BigInt(x),q**(j-1),m),z=0n;for(let i=0;i<q;i++)z=(1n-y*z)%m;return (z+m)%m};
const val=(n,p)=>{p=BigInt(p);let k=0;while(n%p===0n){n/=p;k++}return k};
const order=(x,r)=>{const m=BigInt(r);let z=1n;for(let i=1;i<r;i++){z=z*BigInt(x)%m;if(z===1n)return i}return 0};
function check(){
 const c={divisibility:0,exceptional:0,known_upn:0,primitive:0,profiles:0,source_obstructions:0};
 const ps=Array.from({length:998},(_,i)=>i+2).filter(prime);
 for(let x=2;x<=40;x++)for(const q of [5,11,17,23])for(const j of [1,2]){
  if(modQ(x,q,j,2n)!==1n||modQ(x,q,j,3n)!==BigInt(x%3===2?2:1))throw Error('sign');
  const mq=BigInt(q),v=(x+1)%q===0?1:0;
  if((modQ(x,q,j,mq)===0n)!==Boolean(v)||modQ(x,q,j,mq*mq)===0n)throw Error('exceptional valuation');
  const dem=(x%3===2)!==Boolean(v);let w=modQ(x,q,j,3n*mq);
  if(v)w/=mq;if(w%3n!==BigInt(dem?2:1))throw Error('primitive sign');
  c.profiles++;
  for(const r of ps){c.divisibility++;if(modQ(x,q,j,BigInt(r))!==0n)continue;
   if(r===q){if(!v)throw Error('exceptional');c.exceptional++}
   else {if(order(x,r)!==2*q**j)throw Error('order');c.primitive++}
  }
 }
 const known=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]];
 for(const f of known){const P=f.reduce((s,[p,k])=>s*BigInt(p)**BigInt(k),1n),A=f.reduce((s,[p,k])=>s*(BigInt(p)**BigInt(k)+1n),1n);if(A!==2n*P)throw Error('UPN');
  const H=f.filter(([p,k])=>p===2||k>=2), R=H.filter(([p])=>p>2&&p%3===2);
  const B=(f.find(([p])=>p===3)?.[1]||0)-H.reduce((s,[p,k])=>s+val(BigInt(p)**BigInt(k)+1n,3),0);
  if(B<0||B!==f.filter(([p,k])=>p>2&&k===1).reduce((s,[p])=>s+val(BigInt(p+1),3),0))throw Error('budget');
  for(const [p,N] of H){let b=1,m=N;while(m%2===0){b*=2;m/=2}let x=BigInt(p)**BigInt(b),layers=[];for(let q=5;q<=m;q+=2)if(prime(q)&&q%3===2&&((x%3n===2n)!==((x+1n)%BigInt(q)===0n)))for(let j=1;j<=val(BigInt(m),q);j++)layers.push([q,j]);
   const rr=R.filter(([r])=>r!==p);if(layers.length>B+rr.length)throw Error('count');
   if(B===0&&rr.reduce((s,[r])=>s*BigInt((r-1)/2),1n)%layers.reduce((s,[q,j])=>s*BigInt(q)**BigInt(j),1n)!==0n)throw Error('product');
  }c.known_upn++;
 }
 for(const [q,r,s] of [[13,2731,683],[19,174763,43691],[31,715827883,59],[43,2932031007403,83]]){if(!prime(q)||!prime(r)||!prime(s)||pow(2n,q,BigInt(r))!==BigInt(r-1)||(r+1)%s!==0||s%3!==2||s===5)throw Error('source');c.source_obstructions++}
 const r=1777,s=25781083;if(!prime(r)||!prime(s)||pow(2n,37,BigInt(r*s))!==BigInt(r*s-1)||(r+1)%7||(s+1)%7)throw Error('duplicate 7');c.source_obstructions++;
 if(modQ(4,5,1,1000n)!==205n||!prime(41)||42%3)throw Error('41');return c;
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(check()));
