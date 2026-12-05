/* Exact finite regression tests. Not a proof by finite search. */
function audit(){
  const check=(v,msg)=>{if(!v)throw Error(msg)};
  const pow=(a,b)=>BigInt(a)**BigInt(b);
  const prod=xs=>xs.reduce((a,b)=>a*b,1n);
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a};
  const frac=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]};
  const mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]);
  const diff=(a,b)=>frac(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
  const abs=a=>[a[0]<0n?-a[0]:a[0],a[1]];
  const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
  const eq=(a,b)=>a[0]*b[1]===b[0]*a[1];
  const bit=n=>n.toString(2).length;
  const ceilLog2=n=>n<=1n?0:bit(n-1n);
  const divisors=n=>{let a=[];for(let i=1;i<=n;i++)if(n%i===0)a.push(i);return a};
  const sf=n=>{for(let q=2;q*q<=n;q++)if(n%(q*q)===0)return false;return true};
  const phi=n=>{let r=n,m=n;for(let p=2;p*p<=m;p++){if(m%p===0){r-=r/p;while(m%p===0)m/=p}}if(m>1)r-=r/m;return r};
  const omega=n=>{let r=0;for(let p=2;p*p<=n;p++){if(n%p===0){r++;while(n%p===0)n/=p}}return r+(n>1?1:0)};
  const fact=n=>{let f=new Map();for(let p=2n;p*p<=n;p=p===2n?3n:p+2n){let k=0;while(n%p===0n){n/=p;k++}if(k)f.set(p,k)}if(n>1n)f.set(n,1);return f};
  const val=(p,b)=>{let n=p+1n,k=0;while(n%BigInt(b)===0n){n/=BigInt(b);k++}return k};
  const F=ps=>ps.reduce((a,p)=>mul(a,frac(p+1n,p)),frac(1));
  const memo=new Map();
  function cyc(b,m,R){
    let key=[b,m,R].join(",");
    if(memo.has(key))return memo.get(key);
    let den=prod(divisors(R).filter(d=>d<R).map(d=>cyc(b,m,d)));
    let N=pow(b,m*R)+1n;
    check(N%den===0n,"cyclotomic exact division");
    let Q=N/den;memo.set(key,Q);return Q
  }
  const ordinary=p=>p!==2n&&p!==5n;
  function forest(Q){
    let ff=fact(Q),seen=new Set(),children=new Map(),parent=new Map();
    if([...ff].some(([p,j])=>ordinary(p)&&j!==1))return null;
    let roots=[...ff.keys()].filter(ordinary);
    function add(p,par){
      if(seen.has(p))return false;
      seen.add(p);parent.set(p,par);
      let f=fact(p+1n);
      if([...f].some(([q,j])=>ordinary(q)&&j!==1))return false;
      let ch=[...f.keys()].filter(ordinary);children.set(p,ch);
      for(let q of ch)if(!add(q,p))return false;
      return true
    }
    for(let p of roots)if(!add(p,null))return null;
    let ps=[...seen];if(!lt(F(ps),frac(2)))return null;
    return {roots,ps,children,parent,ff}
  }
  let counts={normalizations:0,protected_omissions:0,source_inputs:0,source_admitted:0,group_pairs:0,unprotected_positive_pairs:0,actual_cut_checks_2:0,actual_cut_checks_5:0,actual_label_cuts:0,actual_own_cuts:0,low_site_products:0,recurrence_profiles:0,recurrence_admitted:0,quantile_profiles:0,totient_products:0};
  let fixtures=[];
  // Independent recursive cyclotomic values and exact rational omission bounds.
  const rad=[1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155];
  for(let beta of [2,5])for(let m=1;m<=5;m++)for(let R of rad){
    let D=m*phi(R),f=frac(cyc(beta,m,R),pow(beta,D));
    check(beta===5?!lt(f,frac(3,4))&&!lt(frac(4,3),f):lt(frac(1,3),f)&&lt(f,frac(3)),"normalization");
    counts.normalizations++;
    for(let R0 of divisors(R).filter(x=>x<R)){
      let r=divisors(R/R0)[1],eps=omega(R/R0)%2?-1:1,D0=m*phi(R0);
      let Q0=cyc(beta,m,R0),g=frac(Q0,pow(beta,D0));if(eps<0)g=frac(g[1],g[0]);
      check(lt(abs(diff(f,g)),frac(beta===5?3:6,pow(beta,m*r))),"omission bound");
      counts.protected_omissions++;
    }
  }
  for(let beta of [2,5])for(let n=1;n<=(beta===2?24:14);n++){
    counts.source_inputs++;
    let src=forest(pow(beta,n)+1n);
    if(!src)continue;
    counts.source_admitted++;
    for(let R of divisors(n).filter(x=>x>1&&x%2===1&&sf(x))){
      let m=n/R,Q=cyc(beta,m,R),S=forest(Q);check(S!==null,"subpacket closure");
      let gamma=beta===2?5:2,c=(S.ff.get(BigInt(gamma))||0)+S.ps.reduce((s,p)=>s+val(p,gamma),0);
      let D=m*phi(R),f=frac(Q,pow(beta,D));
      let W=S.ps.reduce((s,p)=>s+val(p,beta),0);
      for(let R0 of divisors(R).filter(x=>x<R)){
        let r=divisors(R/R0)[1],eps=omega(R/R0)%2?-1:1,D0=m*phi(R0),M=m*r,Q0=cyc(beta,m,R0);
        let core=forest(Q0);check(core!==null,"core closure");
        check(core.ps.every(p=>!S.ps.includes(p)),"core disjointness");
        if(!core.roots.length&&eps>0){counts.unprotected_positive_pairs++;continue}
        counts.group_pairs++;
        let g=frac(Q0,pow(beta,D0));if(eps<0)g=frac(g[1],g[0]);
        fixtures.push({beta,n,m,R,R0,c,W,vertices:S.ps.map(String)});
        for(let T of [...new Set([...Array.from({length:Math.min(M+2,12)},(_,i)=>i+1),M,M+1])]){
          for(let mode of ["label","own"]){
            let U=new Set();
            for(let p of S.ps){
              if(mode==="label"?p+1n>=pow(beta,T):val(p,beta)>=T){
                U.add(p);if(mode==="own"){let q=S.parent.get(p);while(q!==null){U.add(q);q=S.parent.get(q)}}
              }
            }
            check([...U].every(p=>S.parent.get(p)===null||U.has(S.parent.get(p))),"ancestor closure");
            let Ls=S.ps.filter(p=>!U.has(p));
            let hU=[...U].reduce((s,p)=>s+val(p,beta),0),hL=Ls.reduce((s,p)=>s+val(p,beta),0);
            let crossU=(S.ff.get(BigInt(gamma))||0)+[...U].reduce((s,p)=>s+val(p,gamma),0);
            let frontier=[...S.roots.filter(p=>!U.has(p)),...[...U].flatMap(p=>S.children.get(p).filter(q=>!U.has(q)))];
            let C=pow(gamma,crossU)*prod(frontier);
            check(eq(mul(frac(Q),F([...U])),frac(C*pow(beta,hU))),"cut cancellation");
            check(C<=pow(gamma,c)*pow(beta,hL),"cut coefficient");
            let V=frac(C*pow(beta,hU),pow(beta,D)),delta=abs(diff(V,g)),L=Math.min(T,M);
            check(delta[0]>0n,"protected nonzero");
            if(beta===5){
              check(!lt(delta,frac(1,2n*C*pow(5,D0))),"five rational gap");
              check(lt(delta,frac(4*c+3,pow(5,L))),"five upper gap");
              check(pow(5,L)<BigInt(2*(4*c+3))*C*pow(5,D0),"five frontier");
              check(L<D0+c+2+hL,"five low charge");
              counts.actual_cut_checks_5++;
            }else{
              check(!lt(delta,frac(1,9n*C*pow(2,D0))),"binary rational gap");
              check(lt(delta,frac(36*(L+1)**2,pow(2,L))),"binary upper gap");
              check(pow(2,L)<324n*BigInt((L+1)**2)*C*pow(2,D0),"binary frontier");
              check(L<D0+3*c+9+2*ceilLog2(BigInt(L+1))+hL,"binary low charge");
              counts.actual_cut_checks_2++;
            }
            if(mode==="label")counts.actual_label_cuts++;else counts.actual_own_cuts++;
          }
        }
        if(beta===5){
          let levels=new Map();
          for(let p of S.ps){let w=val(p,5);if(w>0&&w<M)levels.set(w,(levels.get(w)||0)+1)}
          check(BigInt(M)<BigInt(D0+c+2)*prod([...levels.values()].map(t=>BigInt(1+t))),"restricted low-site product");
          counts.low_site_products++;
        }
      }
    }
  }
  // Abstract recurrence: only profiles satisfying every required premise are tested.
  let seed=1052;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  for(let i=0;i<10000;i++){
    let B=1+rand(20),M=1+rand(80),ws=Array.from({length:rand(15)},()=>1+rand(60));
    let low=ws.filter(w=>w<M),pref=t=>low.filter(w=>w<t).reduce((a,b)=>a+b,0);
    counts.recurrence_profiles++;
    if(!(M<B+pref(M))||!low.every(w=>w<B+pref(w)))continue;
    let mult=new Map();for(let w of low)mult.set(w,(mult.get(w)||0)+1);
    check(BigInt(M)<BigInt(B)*prod([...mult.values()].map(j=>BigInt(j+1))),"abstract recurrence");
    counts.recurrence_admitted++;
  }
  // Divisor pairing and exact weighted totient ratio identity.
  for(let u=1;u<=999;u+=2){
    let ds=divisors(u),t=ds.length;
    let H=ds.map(d=>1+rand(100)),Y=H.reduce((a,b)=>a+b,0);
    let good=ds.filter((d,i)=>d*d>=u&&H[i]*t<=4*Y).length;
    check(4*good>=t,"quantile");
    counts.quantile_profiles++;
    let lhs=frac(1),rhs=frac(1);
    for(let d of ds)lhs=mul(lhs,frac(d,phi(d)));
    for(let [q,j] of fact(BigInt(u))){
      let k=t*j/(j+1);check(Number.isInteger(k),"weighted exponent integrality");
      rhs=mul(rhs,frac(pow(q,k),pow(q-1n,k)));
    }
    check(eq(lhs,rhs),"weighted totient identity");counts.totient_products++;
  }
  return {counts,fixtures};
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('replay mismatch');console.log(JSON.stringify({...a,replayEqual:true},null,2));
