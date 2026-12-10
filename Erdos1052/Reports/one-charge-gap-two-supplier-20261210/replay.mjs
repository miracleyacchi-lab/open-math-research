// All-size certificate; necessary primality tests only.
function gapReplay(){
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a},rat=(a,b=1n)=>{let d=gcd(a,b);return [a/d,b/d]},mul=(x,y)=>rat(x[0]*y[0],x[1]*y[1]),lt=(x,y)=>x[0]*y[1]<y[0]*x[1],one=[1n,1n],target=rat((1n<<44n)-1n,1n<<43n);
const pm=(a,n,p)=>{let v=1n;while(n){if(n&1n)v=v*a%p;a=a*a%p;n>>=1n;}return v;},memo=new Map;
function possible(n){if(memo.has(n))return memo.get(n);let ok=true;if(n<3n||n===5n||n%2n===0n)ok=false;else {let decided=false;for(const p of [3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n])if(n%p===0n){ok=n===p;decided=true;break;}if(!decided){let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++;}for(const a of [2n,3n,5n,7n,11n,13n,17n]){let x=pm(a,d,n);if(x===1n||x===n-1n)continue;let pass=false;for(let j=1;j<s;j++){x=x*x%n;if(x===n-1n){pass=true;break;}}if(!pass){ok=false;break;}}}}memo.set(n,ok);return ok;}
function subsets(R){let S=[[[],1n]];for(const p of R){const more=S.map(([J,A])=>[[...J,p],A*p]);S=S.concat(more);}return S;}
const tails=new Map;function leaf(m){if(tails.has(m))return tails.get(m);let z=rat(16n,3n*(1n<<BigInt(m+13)));for(let h=m+1;h<=m+11;h+=2){let prime=true;for(let d=2;d*d<=h;d++)if(h%d===0)prime=false;if(prime&&possible((1n<<BigInt(h))-1n)){let d=(1n<<BigInt(h))-2n;z=rat(z[0]*d+2n*z[1],z[1]*d);}}tails.set(m,z);return z;}
function keep(R,f,k,m){let B=1n<<BigInt(m);let c=BigInt(2*(R.length+k)+4);if(lt(f,rat(target[0]*(B-c),target[1]*B)))return false;let cap=one;const all=subsets(R);for(const r of R){let bound=2n*r*(B+1n)-1n;for(const [J,A] of all){if(!J.includes(r))continue;for(let x=2n*A-1n;x<bound;x=2n*x+1n){if(x>B&&possible(x)){bound=x;break;}}}cap=mul(cap,rat(bound+1n,bound-1n));}let z=leaf(m);cap=mul(cap,rat(z[1],z[1]-z[0]));if(k)cap=mul(cap,rat(B+2n,B));return !lt(mul(f,cap),target);}
let states=[{R:[],f:one,k:1,P:[]}],old=1n,rows=[];
for(let m=6;m<=46;m+=4){let B=1n<<BigInt(m),queue=states.map(s=>({...s,lo:old})),out=[],vis=0;while(queue.length){let {R,f,k,P,lo}=queue.pop();vis++;if(!lt(f,[2n,1n]))continue;if(keep(R,f,k,m))out.push({R,f,k,P});for(const [J,A] of subsets(R)){let z=A;for(let w=0;2n*z-1n<=B&&(w===0||k);w++,z*=5n){for(let p=2n*z-1n;p<=B;p=2n*p+1n){if(p<=lo||!possible(p))continue;const R2=R.filter(x=>!J.includes(x)).concat(p).sort((x,y)=>x<y?-1:x>y?1:0);queue.push({R:R2,f:mul(f,rat(p+1n,p)),k:k-Number(w>0),P:P.concat(p),lo:p});}}}}
rows.push([m,vis,out.length]);states=out;old=B;if(!states.length)break;}
if(states.length)throw Error("unclosed");
const q=2n*5n**20n-1n,A=rat(5n**41n+1n,5n**41n),T=rat(1n<<46n,(1n<<45n)+1n),V=rat(q+1n,q-1n),t=rat(BigInt(2*58*58+10*58+13),1n<<58n);
if(!lt(mul(mul(target,V),A),T)||q<=(1n<<44n)+1n||!lt(mul(mul(target,A),rat(t[1],t[1]-t[0])),T)||!lt(mul(mul(rat(4n,3n),rat(q+1n,q)),A),rat(8n,5n))||!lt(mul(mul(mul(mul(rat(12n,11n),rat(14n,13n)),rat(18n,17n)),rat(q+1n,q)),A),rat(32n,25n)))throw Error("margin");
return {rows,closed:true,marginChecks:5};
}
function binaryReplay(){
const N=2**22,flags=new Uint8Array(N+1);flags.fill(1,2);for(let p=2;p*p<=N;p++)if(flags[p])for(let j=p*p;j<=N;j+=p)flags[j]=0;const primes=[];for(let p=2;p<=N;p++)if(flags[p])primes.push(BigInt(p));
function factor(n){let F=new Map;for(const p of primes){if(p*p>n)break;let e=0;while(n%p===0n){n/=p;e++;}if(e)F.set(p,e);}if(n>1n)F.set(n,1);return F;}
const rows=[];
for(let a=1;a<=44;a++){let F=factor((1n<<BigInt(a))+1n),c=F.get(5n)||0;F.delete(5n);let X=c,H=0,P=new Set,S=[],Q=[...F],good=true;while(Q.length){let [p,e]=Q.pop();if(P.has(p)||p===2n||p===5n||e!==1){good=false;break;}P.add(p);F=factor(p+1n);H+=F.get(2n)||0;let w=F.get(5n)||0;X+=w;if(w)S.push([Number(p),w]);F.delete(2n);F.delete(5n);Q.push(...F);}if(good&&X){let Y=(5n**BigInt(X)).toString(2).length-1;if(H+Y===a)rows.push([a,c,X,Y,H,S.sort((x,y)=>x[0]-y[0]),[...P].map(Number).sort((x,y)=>x-y)]);}}
if(JSON.stringify(rows.map(r=>r[0]))!=="[2,6,10,18,22]"||rows.slice(3).some(r=>r[5].length!==2)||JSON.stringify(rows.slice(0,3).map(r=>r.slice(2,4)))!=="[[1,2],[1,2],[2,4]]")throw Error("binary");
const pm=(a,b,m)=>{let v=1n;while(b){if(b&1n)v=v*a%m;a=a*a%m;b>>=1n;}return v;};let hits=[];for(let a=0;a<100;a++)if(pm(2n,BigInt(a),125n)===124n)hits.push(a);if(JSON.stringify(hits)!=="[50]"||pm(2n,100n,125n)!==1n||pm(2n,10n,41n)!==40n||pm(2n,50n,101n)!==100n)throw Error("five capacity");
return rows;
}
const a=gapReplay(),b=binaryReplay();console.log(JSON.stringify({gap:a,binary:b}));
