// Independent integer cross-products and recursive tree summaries.
const ok=b=>{if(!b)throw Error('assertion')}, P=a=>a.reduce((s,x)=>s*x,1n), S=a=>a.reduce((s,x)=>s+x,0n), t=h=>2n**BigInt(h);
function lt(ts,n,d){let z=P(ts.map(x=>x[1]));return S(ts.map(([a,b])=>a*(z/b)))*d<n*z;}
ok(lt([[1n,3n],[1n,7n],[1n,31n],[1n,127n],[8n,3n*t(11)]],13n,25n));
for(const [b,cnum,cden,k] of [[38,64n,75n,42],[37,271n,1050n,39]]){
  ok(lt([[1n,t(37)],[1n,5n**41n],[2n*cnum,cden*t(b)],[173n,2n*(t(50)-2n)],[4n,7n*t(41)],[42n,25n*t(k)]],1n,t(36)));
}
ok(lt([[1n,t(37)],[1n,t(39)],[128n,75n*t(39)]],1n,t(36)));
for(const [h,d] of [[11,23n],[23,47n],[29,233n],[37,223n]])ok((t(h)-1n)%d===0n);
const ls=[3n,7n,31n,127n,8191n,131071n];for(const L of [ls,ls.slice(1)]){let p=P(L),q=S(L.map(x=>p/x));ok((10n*p-2n)*q>t(42)*p);}
ok(2n*5n**16n>t(38)&&t(36)*5n>t(38)&&t(35)*5n>t(37));
function node(m,cs){let x=m*P(cs.map(c=>c.x))-1n;let l=cs.length?cs.reduce((a,c)=>a>c.l?a:c.l,0n):x;let M=m*P(cs.map(c=>c.M)),N=1+cs.reduce((a,c)=>a+c.N,0);let u=(x+1n)*P(cs.map(c=>c.u)),v=x*P(cs.map(c=>c.v));ok(M*v===x*u);let B=M/(l+1n);ok(M%(l+1n)===0n&&B>=t(N-1));for(const c of cs)ok(B>=m*c.B);if(cs.length&&u<2n*v)ok(B*l*v<=u*(x-1n));return{x,l,M,N,u,v,B};}
let count=0;for(const a of [4n,10n,16n])for(const b of [4n,10n,16n])for(const c of [4n,10n,16n])for(const d of [2n,4n,10n,16n])for(const e of [2n,4n,10n,16n])for(const f of [2n,4n,10n,16n]){node(f,[node(d,[node(a,[]),node(b,[])]),node(e,[node(c,[])])]);count++;}
console.log('synthetic trees',count,'scalar controls PASS');
