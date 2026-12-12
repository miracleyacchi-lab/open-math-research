// Independent exact arithmetic replay; run with node.
function replay(){
 const counts={triples:0,profiles:0,congruences:0,discriminants:0,marker_pairs:0,rational_controls:0};
 const gcd=(x,y)=>y?gcd(y,x%y):x,abs=x=>x<0n?-x:x;
 for(let a=1n;a<=28n;a++){
  const n=(1n<<a)+1n,ds=[];
  for(let p=1n;p*p<=n;p++)if(n%p===0n){ds.push(p);if(p*p!==n)ds.push(n/p);}
  for(const C of ds)for(const p of ds){
   if(p<3n||n%(C*p))continue;const q=n/(C*p);if(q<3n)continue;counts.triples++;
   for(let H=0n;(2n<<H)<=p;H++)for(let K=0n;K<=H&&(2n<<K)<=q;K++){
    const X=1n<<H,Z=1n<<K;if(p>=8n*X||q>=8n*Z)continue;
    const d=H-K,j=a-H-K,M=1n<<d;if(j<2n)throw Error("j");
    for(let B=5n;B<=15n;B+=2n){
     const c=p+M*q-B*X,Y=C*abs(p-M*q),A=C*C*B*B-4n*C*(1n<<j);counts.profiles++;
     if((C*c*q-1n)%M!==0n||abs(C*c*q-1n)<M)throw Error("congruence");counts.congruences++;
     if(Y*Y!==A*X*X+2n*C*C*B*c*X+C*C*c*c-4n*C*M)throw Error("discriminant");counts.discriminants++;
    }
   }
  }
 }
 for(let H=1;H<=8;H++)for(let m=0;m<2**H;m++){
  let a=0n,b=0n;for(let j=0;j<H;j++)if(m&(1<<j))a+=1n<<BigInt(j);else b+=1n<<BigInt(j);
  const X=1n<<BigInt(H);if((3n*X-a)+(7n*X-b)-9n*X!==1n)throw Error("marker");counts.marker_pairs++;
 }
 for(let v=1n;v<30n;v+=2n)for(let u=2n*v;u<=12n*v;u++)for(let B=5n;B<=23n;B+=2n){
  const w=B*v-u;if(w<2n*v||w>12n*v||gcd(u,v)!==1n||gcd(w,v)!==1n)continue;
  const numerator=u*w;if((numerator&(numerator-1n))===0n)throw Error("square obstruction");counts.rational_controls++;
 }
 return JSON.stringify(Object.fromEntries(Object.entries(counts).sort()));
}
console.log(replay());
