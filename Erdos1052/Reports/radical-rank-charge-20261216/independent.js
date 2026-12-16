// Independent BigInt arithmetic; no floating logarithms or Python output used.
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const abs=a=>a<0n?-a:a;
const mul=([a,b],[c,d])=>{let x=a*c,y=b*d,g=gcd(x,y);return [x/g,y/g]};
const inv=([a,b])=>[b,a];
const v2=n=>{let s=0;while(n%2n===0n){n/=2n;s++}return s};
const ratv=([a,b])=>v2(a)-v2(b);
const pr=[3n,5n,7n,11n];
let count=0;
for(const q of [3n,5n,7n,11n])for(const m of [1n,2n,3n,4n])for(let mask=1;mask<16;mask++){
  const r=pr.filter((_,i)=>mask>>i&1),s=r.length;
  const build=j=>{let f=[1n,1n];for(let b=0;b<2**j;b++){
    let v=1n,t=0;for(let i=0;i<j;i++)if(b>>i&1){v*=r[i];t++}
    const x=q**(m*v),term=[x+1n,x];f=mul(f,(s-t)%2?inv(term):term);
  }return f};
  const f=build(s),D=m*r.reduce((a,b)=>a*(b-1n),1n);
  if(!(2n*f[0]>f[1]&&f[0]<2n*f[1]&&(f[0]*q**D)%f[1]===0n&&ratv(f)===0))throw Error('Q');
  for(let j=0;j<s;j++){
    const g=build(j),ratio=mul(f,inv(g)),P=r.slice(0,j).reduce((a,b)=>a*(1n+b),1n);
    if(!(abs(ratio[0]-ratio[1])*q**(m*r[j])<4n*ratio[1]))throw Error('tail');
    if(g[0]>2n**BigInt(2**j)*q**(m*P))throw Error('denom');
    if(ratv(g)!==(j?0:(s%2?-1:1)*v2(q**m+1n)))throw Error('v2');count++;
  }
}
console.log('truncation checks',count);
for(let h=1n;h<=256n;h++){let A=2n**h*(2n*h+12n);if(!((2n*h+5n)*2n**h+2n-h<A&&A<=2n**(5n*h)))throw Error('constants')}
console.log('constant checks',256);
let n=0;
function test(us){const s=us.length;let total=0n,terms=us.map(()=>0n);
  function visit(v){if(v.length===s){let t=2n**BigInt(v.filter(x=>x===0).length);total+=t;v.forEach((x,i)=>terms[i]+=t*BigInt(x));return}for(let j=0;j<=us[v.length];j++)visit([...v,j]);}
  visit([]);let w=us.reduce((a,b)=>a*BigInt(b+2),1n);if(total!==w)throw Error('W');
  us.forEach((u,i)=>{if(terms[i]*BigInt(2*(u+2))!==w*BigInt(u*(u+1))||3*(u+1)<2*(u+2))throw Error('weights')});n++;
}
function rec(us){test(us);if(us.length<4)for(let u=1;u<=4;u++)rec([...us,u])}rec([]);
console.log('aggregate coefficient checks',n);
