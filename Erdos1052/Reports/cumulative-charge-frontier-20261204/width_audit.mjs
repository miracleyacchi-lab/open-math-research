function widthAudit(){
 let st=9122026n;const rand=n=>{st=(1664525n*st+1013904223n)%4294967296n;return Number((st>>6n)%BigInt(n))};
 const c={forests:0,activeLeaves:0,coefficientNorm:0,supportIdeals:0,degreeChecks:0,parityChecks:0,prefixGapChecks:0,exactSourceCases:0,integerCapChecks:0};
 const check=(x,m)=>{if(!x)throw Error(m)},abs=x=>x<0n?-x:x,pow=(p,k)=>BigInt(p)**BigInt(k);
 function mul(a,b){const out=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)out[i+j]+=a[i]*b[j];return out}
 function evalP(a){return a.reduceRight((acc,x)=>5n*acc+x,0n)}
 function process(p,h,w){
   const n=p.length, ch=Array.from({length:n},()=>[]),roots=[];
   for(let i=0;i<n;i++)if(p[i]===-1)roots.push(i);else ch[p[i]].push(i);
   const P=[],active=[],U=[],val=[],H=h.reduce((x,y)=>x+y,0),W=w.reduce((x,y)=>x+y,0);
   for(let i=n-1;i>=0;i--){
    let poly=ch[i].reduce((x,j)=>mul(x,P[j]),[pow(2,h[i])]);
    poly=Array(w[i]).fill(0n).concat(poly);poly[0]-=1n;P[i]=poly;val[i]=evalP(poly);
    if(val[i]<=1n)return;
    active[i]=w[i]>0||ch[i].some(j=>active[j]);
    if(active[i])U[i]=pow(2,h[i])*ch[i].reduce((x,j)=>x*(active[j]?U[j]:val[j]),1n)+1n;
    else {check(P[i].length===1,"inactive constant");U[i]=val[i]}
   }
   const L=active.reduce((x,z,i)=>x+(z&&!ch[i].some(j=>active[j])?1:0),0);
   const normMajorant=2n*roots.reduce((x,i)=>x*U[i],1n)+1n;
   const G=roots.reduce((x,i)=>mul(x,P[i]),[2n]);G[0]-=1n;
   const norm=G.reduce((x,y)=>x+abs(y),0n);
   check(norm<=normMajorant&&normMajorant<=pow(2,H+L+1)+1n,"width norm");c.coefficientNorm++;c.activeLeaves+=L;
   check(G.length===W+1,"degree");c.degreeChecks++;
   check(G[0]%2n!==0n&&G.slice(1).every(x=>x%2n===0n),"parity");c.parityChecks++;
   let ideals=[];for(let i=n-1;i>=0;i--)ideals[i]=active[i]?ch[i].reduce((x,j)=>x*ideals[j],1n)+(w[i]>0?1n:0n):1n;
   // If w=0 active, skipping that vertex introduces no additional charged ideal.
   const I=roots.reduce((x,i)=>x*ideals[i],1n),s=G.map((v,i)=>v!==0n?i:-1).filter(i=>i>=0);
   check(BigInt(s.length)<=I,"support ideals");c.supportIdeals++;
   let value=evalP(G),e=0,v=value;
   while(v>1n&&v%5n===0n){v/=5n;e++}
   if(v===1n&&e>W&&pow(2,H)<pow(5,e-W)){
      const X=e-W;c.exactSourceCases++;
      let prefix=0n;
      for(let i=0;i<s.length-1;i++){prefix+=G[s[i]]*pow(5,s[i]);const gap=s[i+1]-s[i];check(prefix!==0n&&prefix%pow(5,s[i+1])===0n,"prefix congruence");check(pow(5,gap)<=norm,"prefix gap");c.prefixGapChecks++}
      let b=0;while(pow(5,b+1)<=pow(2,L+1))b++;
      check(BigInt(e)<=BigInt(X)+(I-1n)*BigInt(X+b),"width cap");c.integerCapChecks++;
   }
   c.forests++;
 }
 for(let j=0;j<1400;j++){
   const n=1+rand(12),p=[],h=[],w=[];
   for(let i=0;i<n;i++){p[i]=i===0||rand(4)===0?-1:rand(i);h[i]=1+rand(6);w[i]=rand(4);if(h[i]===1&&w[i]===0)h[i]=2}
   process(p,h,w)
 }
 // Three exact local closures: e=1,2,4.
 process([-1],[2],[0]); // 3
 process([-1,-1],[1,3],[0,0]); // synthetic (not an actual source)
 process([-1,-1,1,2],[2,1,1,4],[0,0,0,1]); // synthetic
 function fac(n){let out=[];for(let x=2n;x*x<=n;x+=(x===2n?1n:2n))while(n%x===0n){out.push(x);n/=x}if(n>1n)out.push(n);return out}
 for(let e=1;e<=10;e++){
    const p=[],h=[],w=[],seen=new Set();let ok=true;
    function add(q,par){if(q===2n||q===5n||seen.has(q.toString())){ok=false;return}seen.add(q.toString());const i=p.length;p.push(par);let a=q+1n,hh=0,ww=0;while(a%2n===0n){hh++;a/=2n}while(a%5n===0n){ww++;a/=5n}h.push(hh);w.push(ww);for(const x of fac(a))add(x,i)}
    for(const q of fac((pow(5,e)+1n)/2n))add(q,-1);
    if(ok)process(p,h,w)
 }
 return {status:"PASS",counts:c,scope:"Finite exact integer polynomial regressions, mostly synthetic trees. Exact local closures need not be global solutions."}
}
console.log(JSON.stringify(widthAudit(),null,2));
