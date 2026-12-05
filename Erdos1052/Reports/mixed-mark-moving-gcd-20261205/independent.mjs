/* Independent exact primitive pseudo-remainder gcd, no symbolic factorization. */
function audit(){
 const chk=(x,msg)=>{if(!x)throw Error(msg)};
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const pow=(b,n)=>BigInt(b)**BigInt(n);
 const facmemo=new Map();
 function factors(n){
  if(facmemo.has(n))return facmemo.get(n);
  const key=n,f=new Map();
  for(let p=2n;p*p<=n;p=p===2n?3n:p+2n){let j=0;while(n%p===0n){n/=p;j++}if(j)f.set(p,j)}
  if(n>1n)f.set(n,1);facmemo.set(key,f);return f;
 }
 const ordinary=p=>p!==2n&&p!==5n;
 const prod=a=>a.reduce((x,y)=>x*y,1n);
 function tree(p,b){
  const seen=new Set();
  function tr(p){
    if(seen.has(p))throw Error("collision");seen.add(p);const f=factors(p+1n);
    if([...f].some(([q,j])=>ordinary(q)&&j!==1))throw Error("square");
    return {p,h:f.get(BigInt(b))||0,w:f.get(BigInt(7-b))||0,ch:[...f.keys()].filter(ordinary).map(tr)};
  }
  try{
    const t=tr(p);
    if(prod([...seen].map(q=>q+1n))>=2n*prod([...seen]))return null;
    return t;
  }catch(e){return null}
 }
 const rows=t=>[t,...t.ch.flatMap(rows)];
 function trim(a){while(a.length&&a[a.length-1]===0n)a.pop();return a}
 function primitive(a){
   a=trim(a);if(!a.length)return a;
   let d=0n;for(let c of a)d=gcd(d,c);
   if(a[a.length-1]<0n)d=-d;
   return a.map(c=>c/d);
 }
 function mul(a,b){
   let r=Array(a.length+b.length-1).fill(0n);
   for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];
   return trim(r)
 }
 function subMono(a,i,c){while(a.length<=i)a.push(0n);a[i]-=c;return trim(a)}
 function rem(a,b){
   a=primitive(a.slice());b=primitive(b.slice());chk(b.length,"divisor zero");
   while(a.length>=b.length){
     let h=a.length-b.length,la=a[a.length-1],lb=b[b.length-1];
     a=a.map(x=>x*lb);
     for(let i=0;i<b.length;i++)a[i+h]-=la*b[i];
     a=primitive(a)
   }
   return a
 }
 function pgcd(a,b){a=primitive(a.slice());b=primitive(b.slice());while(b.length){const r=rem(a,b);a=b;b=r}return primitive(a)}
 function pol(t,b,marks){
    let J=marks.get(t.p)||0,p=[pow(b,t.h)*pow(7-b,t.w)];
    for(let c of t.ch){const x=pol(c,b,marks);p=mul(p,x.p);J+=x.J}
    return {p:subMono(p,J,1n),J}
 }
 const at1=a=>a.reduce((x,y)=>x+y,0n);
 const counts={local_roots:0,binomial_factorizations:0,source_prime_checks:0,small_error_checks:0,positive_mark_checks:0,subset_mark_checks:0,subset_positive_checks:0,zero_controls:0,polynomial_gcds:0};
 for(const [b,maxn] of [[2,24],[5,14]])for(let base=1;base<=maxn;base++){
  for(const p of [...factors(pow(b,base)+1n).keys()].filter(ordinary)){
   const t=tree(p,b);if(!t)continue;counts.local_roots++;
   const rr=rows(t);
   const H=rr.reduce((z,v)=>z+v.h,0),W=rr.reduce((z,v)=>z+v.w,0);
   chk(p*prod(rr.map(x=>x.p+1n))===pow(b,H)*pow(7-b,W)*prod(rr.map(x=>x.p)),"cancellation");
   for(const n of [base,3*base,5*base])for(let q=1;q<=6;q++){
    if(n<q)continue;counts.binomial_factorizations++; // same input domain, no factorization in this implementation
    if(BigInt(q)%p===0n)continue;counts.source_prime_checks++;
    let f=Array(q+1).fill(0n);f[0]=pow(b,n);f[q]=1n;
    chk(at1(f)%p===0n,"root source");
    const B=pow(b,Math.floor(n/q)),env=pow(B+1n,q)<2n*pow(B,q);
    const js=new Map(rr.map(v=>[v.p,Math.floor((q*v.h+Math.floor(n/2))/n)]));
    const err=rr.reduce((s,v)=>s+Math.abs(q*v.h-n*js.get(v.p)),0);
    let {p:P,J}=pol(t,b,js);chk(at1(P)===p&&P.length-1<=J,"tree polynomial");
    if(env&&q+err<n&&4*err<=n){
      const G=pgcd(f,P);counts.polynomial_gcds++;
      chk(at1(G)%p!==0n,"selected factor absent");
      counts.small_error_checks++;if(J)counts.positive_mark_checks++;
    }
    for(const v of rr){const j=js.get(v.p),e=Math.abs(q*v.h-n*j);if(j&&env&&q+e<n&&4*e<=n){
       const G=pgcd(f,pol(t,b,new Map([[v.p,j]])).p);counts.polynomial_gcds++;
       chk(at1(G)%p!==0n,"subset selected factor absent");counts.subset_mark_checks++;counts.subset_positive_checks++;
    }}
   }
  }
 }
 const t=tree(13n,2),f=[64n,0n,0n,0n,1n];
 for(let j1=0;j1<=4;j1++)for(let j2=0;j2<=4;j2++){
   const P=pol(t,2,new Map([[13n,j1],[7n,j2]])).p,G=pgcd(f,P);counts.polynomial_gcds++;
   if(at1(G)%13n===0n){const err=Math.abs(4-6*j1)+Math.abs(12-6*j2);chk(4*err>6||4+err>=6,"old zero outside condition");counts.zero_controls++}
 }
 // binomial_factorizations is just matched input count; rename to avoid claiming factoring.
 counts.binomial_inputs=counts.binomial_factorizations;delete counts.binomial_factorizations;
 return counts
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('replay mismatch');console.log(JSON.stringify({counts:a,replayEqual:true},null,2));
