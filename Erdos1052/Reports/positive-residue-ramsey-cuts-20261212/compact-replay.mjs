// Independent compact regression; synthetic integer trees and polynomial fixtures, not UPN search.
const out=(function compactReplay(){
  const ct={abstract_weighted_polynomials:0,weighted_degree_controls:0,weighted_reservations:0,positive_tree_profiles:0,positive_norm_controls:0,coefficient_controls:0,homogeneous_blocks:0,binomial_controls:0,linear_mixed_controls:0};
  let seed=4201;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const pow=(p,k)=>BigInt(p)**BigInt(k),mod=(x,m)=>((x%m)+m)%m,prod=a=>a.reduce((x,y)=>x*y,1n);
  function wt(s,W){let t=0n;for(let i=0;i<W.length;i++)if(s>>i&1)t+=W[i];return t}
  function indices(s,n){return Array.from({length:n},(_,i)=>i).filter(i=>s>>i&1)}
  function zeta(c,n){let a=c.slice();for(let i=0;i<n;i++)for(let s=0;s<a.length;s++)if(s>>i&1)a[s]+=a[s^(1<<i)];return a}
  function mobius(c,n){let a=c.slice();for(let i=0;i<n;i++)for(let s=0;s<a.length;s++)if(s>>i&1)a[s]-=a[s^(1<<i)];return a}
  function vp(x,p){if(x<0n)x=-x;check(x>0n,"vp zero");let i=0;while(x%BigInt(p)===0n){x/=BigInt(p);i++}return i}
  for(const p of [2,3,5])for(let k=1;k<=3;k++)for(let j=0;j<24;j++){
    const n=3+rand(5),M=pow(p,k),pi=Array.from({length:n},()=>rand(5));pi[0]=0;
    const W=pi.map(t=>pow(p,t)),N=1<<n;
    const c=Array.from({length:N},(_,s)=>{if(s===0)return 0n;const I=indices(s,n),h=Math.max(...I.map(i=>pi[i]))+I.length-1;return BigInt(rand(31)-15)*pow(p,h)});
    const f=zeta(c,n),g=f.map(x=>mod(x,M)===0n?1n:0n),gc=mobius(g,n);
    for(let s=0;s<N;s++){if(wt(s,W)>M-1n)check(mod(gc[s],BigInt(p))===0n,"weighted degree");ct.weighted_degree_controls++}
    for(let r=0;r<n;r++){const F=(N-1)^(1<<r);if(wt(F,W)<M)continue;
      let found=false;for(let s=1;s<N;s++)if(!(s>>r&1)&&g[s]===1n&&wt(F^s,W)<=M-1n){found=true;for(let i=0;i<n;i++)if(i!==r&&W[i]>=M)check(s>>i&1,"high precision omitted");break}
      check(found,"reservation");ct.weighted_reservations++;
    }
    ct.abstract_weighted_polynomials++;
  }
  for(let j=0;j<72;j++){
    const n=4+rand(4),p=[],h=[],w=[],seen=new Set();
    for(let i=0;i<n;i++){let a=2+rand(9),b=rand(4),q;for(;;){q=pow(2,a)*pow(5,b)-1n;if(q>9n&&q%5n!==0n&&!seen.has(q.toString()))break;a++}seen.add(q.toString());p.push(q);h.push(a);w.push(b)}
    // Two disjoint parent groups below one common parent; all cuts are leaves.
    const split=1+rand(n-1),m0=pow(2,1+rand(4))*pow(5,rand(3)),m1=pow(2,1+rand(4))*pow(5,rand(3)),m2=pow(2,1+rand(4))*pow(5,rand(3));
    const C=[1n,2n,5n,25n][rand(4)],Z=p.map(q=>q%10n);
    const N=1<<n;
    const Qs=Array.from({length:N},(_,s)=>{const r=p.map((q,i)=>s>>i&1?Z[i]:q);return C*(m2*(m0*prod(r.slice(0,split))-1n)*(m1*prod(r.slice(split))-1n)-1n)});
    const Q=Qs[0],S=C*m0*m1*m2*prod(p.map(q=>q+1n)),c=mobius(Qs,n);
    for(let s=1;s<N;s++){
      const I=indices(s,n),mask0=I.some(i=>i<split),mask1=I.some(i=>i>=split);
      let valprod=C*m2*(mask0?m0:1n)*(mask1?m1:1n)*prod(I.map(i=>p[i]-Z[i]));
      // Unchanged group labels are not necessarily 2,5-coprime in this synthetic tree:
      // incorporate their exact factors when one group is untouched.
      if(!mask0)valprod*=m0*prod(p.slice(0,split))-1n;
      if(!mask1)valprod*=m1*prod(p.slice(split))-1n;
      for(const prime of [2,5]){check(vp(c[s],prime)===vp(valprod,prime),"tree coefficient");ct.coefficient_controls++}
      check(Qs[s]<Q&&Qs[s]>=1n&&Qs[s]*prod(I.map(i=>p[i]+1n))<=S*prod(I.map(i=>Z[i])),"positive norm");
      if(s!==N-1)check(Qs[s]>1n,"nonunit");ct.positive_norm_controls++;
    }
    ct.positive_tree_profiles++;
  }
  function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
  function choose(a,b){let x=1n;for(let i=1;i<=b;i++)x=x*(a-BigInt(i-1))/BigInt(i);return x}
  for(let k=1;k<=4;k++)for(let l=1;l<=4;l++)for(let d=1;d<=9;d++){
    const m=pow(2,k)*pow(5,l);let L=1n;for(let i=1;i<=d;i++)L=L*BigInt(i)/gcd(L,BigInt(i));L*=m;
    let sum=0n;for(let i=1;i<=d;i++){const c=choose(L,i);check(c%m===0n,"homogeneous binomial");ct.binomial_controls++;sum+=BigInt(rand(10000)-5000)*c}
    check(sum%m===0n,"homogeneous sum");ct.homogeneous_blocks++;
  }
  for(let j=0;j<80;j++){
    const n=11+rand(25),a=Array.from({length:n},()=>BigInt(rand(10))),U=Array.from({length:n-1},(_,i)=>i+1);let B=[];
    while(U.length>=10){let x=0n,seen=new Map([["0",0]]),done=false;for(let i=0;i<10;i++){x=mod(x+a[U[i]],10n);if(seen.has(x.toString())){const s=seen.get(x.toString());B.push(...U.splice(s,i-s+1));done=true;break}seen.set(x.toString(),i+1)}check(done,"prefix")}
    check(B.length>0&&n-B.length<=10&&mod(B.reduce((v,i)=>v+a[i],0n),10n)===0n,"mixed linear");ct.linear_mixed_controls++;
  }
  return ct;
})();
console.log(JSON.stringify(out));
