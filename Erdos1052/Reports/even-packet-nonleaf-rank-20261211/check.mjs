// Independent exact replay: modular Mobius product, not recursive division.
function run(){
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const mobius=n=>{let s=1;for(let p=2;p<=n;p++){if(n%p===0){n/=p;s=-s;if(n%p===0)return 0}}return s};
 const mod=(x,m)=>(x%m+m)%m;
 const inv=(a,m)=>{let r=m,s=a,t=0n,u=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[t,u]=[u,t-q*u]}if(r!==1n)throw Error('nonunit');return mod(t,m)};
 const ok=x=>{if(!x)throw Error('assert')};let packets=0,products=0,lines=0,bounds=0,multi=0,anchors=0;
 for(const beta of [5n,7n,11n,13n,17n,19n,29n,53n])for(const b of [2,4,8,16])for(let d=3;d<=99;d+=2){
  let fs=[];for(let f=1;f<=d;f++)if(d%f===0&&mobius(d/f)!==0)fs.push(f);
  let t=b*fs[0],M=beta**BigInt(t+1),v=1n;
  for(const f of fs){let x=mod(1n+beta**BigInt(b*f),M);v=mod(v*(mobius(d/f)>0?x:inv(x,M)),M)}
  ok(v===mod(1n+BigInt(mobius(d/fs[0]))*beta**BigInt(t),M));
  ok(v!==mod(1n-2n*beta**BigInt(t),M));packets++;
 }
 for(const beta of [5n,7n,11n,13n,29n,53n])for(let mask=1;mask<4096;mask++){
  let w=[];for(let i=0;i<12;i++)if((mask>>i)&1)w.push(i+1);
  if(w.length%2||w.length>6)continue;let t=w[0],M=beta**BigInt(t+1),v=1n;
  for(let j of w)v=mod(v*mod(2n*beta**BigInt(j)-1n,M),M);
  ok(v===mod(1n-2n*beta**BigInt(t),M));products++;
 }
 for(let w=1;w<40;w++)for(let w2=1;w2<40;w2++)if(w!==w2){ok(-w2!==-w);lines++}
 for(const [n,d] of [[208n,105n],[3536n,1925n],[57256n,29435n],[10862592n,5669125n]]){ok(n<2n*d);bounds++}
 ok(4n*8n*32n*96n*20615n===32768n*3n*7n*31n*95n);
 for(let x=0;x<20;x++)for(let y=0;y<20;y++)for(let z=0;z<10;z++){
  const p=5n**BigInt(x)*29n**BigInt(y)*53n**BigInt(z),q=2n*p-1n;
  ok(q%8n===1n);ok(q%3n===((x+y+z)%2?0n:1n));ok(p%8n===((x+y+z)%2?5n:1n));multi++;
 }
 for(const [p,q] of [[13n,7n],[313n,157n],[157n,79n]]){ok(p+1n===2n*q);anchors++}ok(79n+1n===16n*5n);
 console.log(JSON.stringify({packets,products,lines,bounds,multi,anchors}));
}
run();
