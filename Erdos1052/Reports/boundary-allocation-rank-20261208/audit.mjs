function audit() {
  const check=(v,msg)=>{if(!v)throw Error(msg)};
  const abs=x=>x<0n?-x:x, pow=(b,e)=>BigInt(b)**BigInt(e), prod=xs=>xs.reduce((s,x)=>s*x,1n);
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
  const ceilLog=(b,n)=>{let k=0,z=1n;while(z<n){z*=BigInt(b);k++}return k};
  const key=v=>v.join(",");
  const vec=(d,i=-1,e=1)=>Array.from({length:d},(_,j)=>j===i?e:0);
  const mon=(d,c=1n,i=-1,e=1)=>c===0n?new Map():new Map([[key(vec(d,i,e)),c]]);
  function add(A,k,c){let s=(A.get(k)??0n)+c;if(s)A.set(k,s);else A.delete(k)}
  function sum(A,B,s=1n){let R=new Map(A);for(let[k,c]of B)add(R,k,s*c);return R}
  function mul(A,B){let R=new Map();for(let[k,c]of A)for(let[l,d]of B){let a=k.split(",").map(Number),b=l.split(",").map(Number);add(R,key(a.map((x,i)=>x+b[i])),c*d)}return R}
  function scale(A,c){return new Map([...A].filter(([k,z])=>c*z!==0n).map(([k,z])=>[k,c*z]))}
  const norm=A=>[...A.values()].reduce((s,x)=>s+abs(x),0n);
  const ev=(A,x)=>[...A].reduce((s,[k,c])=>s+c*prod(k.split(",").map((v,i)=>x[i]**BigInt(v))),0n);
  function zpoly(d,C){let p=new Map();for(let i=0;i<C.length;i++)if(C[i])add(p,key(vec(d,0,i)),C[i]);return p}
  const coefNorm=C=>C.reduce((s,x)=>s+abs(x),0n);
  const counts={syntheticProfiles:0,genuineBalances:0,genuineNonemptyCuts:0,genuineUsableCuts:0,oneExceptionalSystems:0,simultaneousSystems:0,normChecks:0,zeroClusters:0,adjacentRows:0,coordinateRankChecks:0,coordinateBounds:0,actualGcdIdentities:0,exactEliminationIdentities:0,allocationIdentities:0,mod137Classes:0,sourceCollisionControls:0};
  function rank(A,d){
    A=A.map(v=>v.map(BigInt));let r=0;
    for(let j=0;j<d;j++){
      let p=A.findIndex((v,i)=>i>=r&&v[j]!==0n);if(p<0)continue;
      [A[p],A[r]]=[A[r],A[p]];let a=A[r][j];
      for(let i=r+1;i<A.length;i++){let b=A[i][j];if(!b)continue;for(let k=j;k<d;k++)A[i][k]=a*A[i][k]-b*A[r][k];let h=A[i].reduce((s,x)=>gcd(s,x),0n);if(h>1n)A[i]=A[i].map(x=>x/h)}
      r++;
    }return r;
  }
  function cluster(A,b,u,J){
    check(norm(A)<pow(b,J),"strict norm");counts.normChecks++;
    let terms=[...A].map(([k,c])=>{let a=k.split(",").map(Number);return {a,c,e:a.reduce((s,x,i)=>s+x*u[i],0)}}).sort((a,b)=>a.e-b.e);
    let out=[],blocks=[];
    for(let t of terms){if(!blocks.length||t.e-blocks.at(-1).at(-1).e>=J)blocks.push([]);blocks.at(-1).push(t)}
    for(let block of blocks){let e0=block[0].e;check(block.reduce((s,t)=>s+t.c*pow(b,t.e-e0),0n)===0n,"zero cluster");counts.zeroClusters++;
      for(let i=1;i<block.length;i++){let v=block[i].a.map((z,j)=>z-block[i-1].a[j]),rhs=v.reduce((s,z,j)=>s+z*u[j],0);check(rhs>=0&&rhs<J,"gap");out.push(v);counts.adjacentRows++}
    }return out;
  }
  function coord(M,d,u,J,kappa){
    let k=rank(M,d),k0=rank(M.map(a=>a.slice(1)),d-1);
    check(k===k0+1,"source coordinate not free");counts.coordinateRankChecks++;
    check(BigInt(u[0])**2n<=BigInt(J)**2n*BigInt(k)**BigInt(k)*BigInt(kappa)**BigInt(2*(k-1)),"coordinate bound");
    counts.coordinateBounds++;
  }
  function forestPoly(rows,roots,multipliers,d){
    let ps=[];
    for(let i=0;i<rows.length;i++){let f=multipliers[i];for(let j of rows[i].ch)f=mul(f,ps[j]);ps.push(sum(f,mon(d),-1n))}
    let P=mon(d);for(let i of roots)P=mul(P,ps[i]);return P;
  }
  function one(beta,g,rows,roots,C,P,Q){
    let r=rows.length,x=pow(beta,g);
    for(let star=0;star<r;star++){
      const ids=rows.map((_,i)=>i).filter(i=>i!==star),ix=new Map(ids.map((i,j)=>[i,j+1])),d=r,B=prod(ids.map(i=>rows[i].b)),u=[g,...ids.map(i=>rows[i].h)];
      let R0=forestPoly(rows,roots,rows.map((v,i)=>i===star?mon(d,0n):mon(d,v.b,ix.get(i))),d);
      let Rall=forestPoly(rows,roots,rows.map((v,i)=>i===star?mon(d):mon(d,v.b,ix.get(i))),d);
      let R1=sum(Rall,R0,-1n),Y=mon(d,B);for(let i of ids)Y=mul(Y,mon(d,1n,ix.get(i)));
      let A=sum(sum(scale(mul(Y,R0),C),mul(zpoly(d,P),R1)),mul(Y,zpoly(d,Q)),-1n);
      check(norm(R0)+norm(R1)<=pow(2,r)*B,"linear split norm");
      let limit=B*B*(pow(2,r)*(C+coefNorm(P))+coefNorm(Q)),J=ceilLog(beta,limit)+1;
      check(ev(A,u.map(v=>pow(beta,v)))===0n,"eliminated equation");counts.exactEliminationIdentities++;
      let M=cluster(A,beta,u,J);for(let v of M)check(v.slice(1).every(z=>abs(BigInt(z))<=2n),"other columns");
      coord(M,d,u,J,2);counts.oneExceptionalSystems++;
    }
  }
  function simultaneous(beta,g,rows,roots,C,P,Q,alloc){
    let r=rows.length,d=r+1,D=prod(alloc.map(v=>v.den)),u=[g,...rows.map(v=>v.h)],x=pow(beta,g);
    // Work with cleared row polynomials and keep one denominator per subtree.
    const Ms=alloc.map((a,i)=>mul(scale(zpoly(d,a.G),a.num),mon(d,1n,i+1)));
    let fs=[],ds=[];
    for(let i=0;i<r;i++){let f=Ms[i],dd=alloc[i].den;for(let j of rows[i].ch){f=mul(f,fs[j]);dd*=ds[j]}fs.push(sum(f,mon(d,dd),-1n));ds.push(dd)}
    let V=mon(d,C);for(let i of roots)V=mul(V,fs[i]);
    check(prod(roots.map(i=>ds[i]))===D,"denominator");
    let A=sum(V,scale(zpoly(d,Q),D),-1n),W=mon(d,C);for(let m of Ms)W=mul(W,m);
    let E=sum(W,scale(zpoly(d,P),D),-1n);
    let M0=prod(alloc.map(a=>{let v=a.num*coefNorm(a.G);return v>a.den?v:a.den})),J=ceilLog(beta,M0*(pow(2,r)*C+coefNorm(P)+coefNorm(Q)))+1;
    let xx=u.map(v=>pow(beta,v));check(ev(A,xx)===0n&&ev(E,xx)===0n,"two exact equations");counts.allocationIdentities++;
    let M=cluster(A,beta,u,J).concat(cluster(E,beta,u,J));for(let v of M)check(v.slice(1).every(z=>abs(BigInt(z))<=1n),"multiaffine");
    coord(M,d,u,J,1);counts.simultaneousSystems++;
  }
  function labels(beta,rows,roots,C,g){
    let p=[],ms=[];for(let v of rows){let m=v.b*pow(beta,v.h);check(m>=2n,"multiplier");ms.push(m);p.push(m*prod(v.ch.map(i=>p[i]))-1n);check(p.at(-1)>1n,"positive label")}
    let L=C*prod(ms),q=C*prod(roots.map(i=>p[i]));return {L,q,p,ms};
  }
  let seed=105220261208n;function rnd(n){seed=(seed*48271n)%2147483647n;return Number(seed%BigInt(n))}
  for(let t=0;t<400;t++){
    let beta=t%2?2:5,g=1+rnd(12),n=1+rnd(6),rows=[],roots=[],alloc=[],x=pow(beta,g),C=1n+BigInt(rnd(7));
    for(let i=0;i<n;i++){
      let c=rnd(Math.min(3,roots.length)+1),ch=[];for(let j=0;j<c;j++)ch.push(roots.splice(rnd(roots.length),1)[0]);
      let h= i===0?g+1+rnd(6):1+rnd(8);
      let den=BigInt(1+rnd(4)),num=BigInt(1+rnd(5)),G=[BigInt(rnd(5)-2)*2n*den,2n*den];if(G[0]+G[1]*x<=0n)G[0]=2n*den;
      if(t%3===0)G=[2n*den*BigInt(1+rnd(8))];
      let b=num*(G[0]+(G[1]??0n)*x)/den;check(b>=2n&&b%2n===0n,"even cofactor");
      rows.push({b,h,ch});roots.push(i);alloc.push({num,den,G});
    }
    let z=labels(beta,rows,roots,C,g);check(z.L%x===0n&&z.q>x,"synthetic size");let P=[0n,z.L/x],Q=[z.q-x,1n];
    one(beta,g,rows,roots,C,P,Q);simultaneous(beta,g,rows,roots,C,P,Q,alloc);counts.syntheticProfiles++;
  }
  function factor(n){let a=[];for(let q=2n;q*q<=n;q+=(q===2n?1n:2n)){let k=0;while(n%q===0n){n/=q;k++}if(k)a.push([q,k])}if(n>1n)a.push([n,1]);return a}
  function forest(beta,n){
    let rows=[],seen=new Set(),gamma=7-beta,c=0,roots=[];
    function visit(p){check(!seen.has(String(p)),"supply");seen.add(String(p));let f=factor(p+1n),h=f.find(([q])=>q===BigInt(beta))?.[1]??0,w=f.find(([q])=>q===BigInt(gamma))?.[1]??0,ch=f.filter(([q])=>q!==2n&&q!==5n);check(ch.every(([q,k])=>k===1),"square");let ids=ch.map(([q])=>visit(q));rows.push({p,h,w,ch:ids});return rows.length-1;}
    let Q=pow(beta,n)+1n;for(let[p,k]of factor(Q)){if(p===BigInt(gamma)){c=k;continue}check(p!==BigInt(beta)&&k===1,"source");roots.push(visit(p))}
    return {rows,roots,c,gamma,Q,seen};
  }
  for(let[a,e]of [[2,1],[6,1],[18,4]]){
    let f2=forest(2,a),f5=forest(5,e),p=[...f2.rows,...f5.rows].map(v=>v.p);
    check(new Set(p.map(String)).size===p.length,"disjoint");check((pow(2,a)+1n)*(pow(5,e)+1n)*prod(p.map(q=>q+1n))===pow(2,a+1)*pow(5,e)*prod(p),"E");counts.genuineBalances++;
    for(let[beta,n,f]of [[2,a,f2],[5,e,f5]]){
      for(let mask=1;mask<(1<<f.rows.length);mask++){
        let U=f.rows.map((_,i)=>i).filter(i=>mask&(1<<i)),S=new Set(U);
        if(f.rows.some((v,i)=>!S.has(i)&&v.ch.some(j=>S.has(j))))continue;
        counts.genuineNonemptyCuts++;
        let rows=U.map(i=>{let v=f.rows[i];return {h:v.h,b:pow(f.gamma,v.w)*prod(v.ch.filter(j=>!S.has(j)).map(j=>f.rows[j].p)),ch:v.ch.filter(j=>S.has(j)).map(j=>U.indexOf(j))}});
        let roots=f.roots.filter(i=>S.has(i)).map(i=>U.indexOf(i)),C=pow(f.gamma,f.c)*prod(f.roots.filter(i=>!S.has(i)).map(i=>f.rows[i].p));
        let z=labels(beta,rows,roots,C,1);
        check(z.q===f.Q&&gcd(z.L,z.q)===C,"actual gcd");
        counts.actualGcdIdentities++;
        if(z.L%BigInt(beta))continue;
        let P=[0n,z.L/BigInt(beta)],Q=Array(n+1).fill(0n);Q[0]=Q[n]=1n;
        one(beta,1,rows,roots,C,P,Q);
        simultaneous(beta,1,rows,roots,C,P,Q,rows.map(v=>({num:1n,den:1n,G:[v.b]})));
        counts.genuineUsableCuts++;
      }
    }
  }
  function modPow(b,e,m){let x=BigInt(b)%m,z=1n;for(let n=BigInt(e);n>0n;n>>=1n,x=x*x%m)if(n&1n)z=z*x%m;return z}
  check(factor(137n).length===1&&factor(137n)[0][0]===137n&&factor(23n)[0][0]===23n,"primes");
  check(modPow(5,68,137n)===136n,"137 residue");
  check(137n+1n===2n*3n*23n&&23n+1n===8n*3n,"double supply");counts.sourceCollisionControls++;
  for(let i=0;i<1000;i++){let e=68*(2*i+1);check(e%8===4&&modPow(5,e,137n)===136n,"odd multiples");counts.mod137Classes++}
  return {counts,scope:"All generated synthetic forests have positive integer labels, not asserted prime or globally admissible. Genuine balances have e<41. P in these finite controls is an artificial polynomial identity at one x, not asserted a genuine leading-truncation exception. The universal theorems are symbolic. No H2 witness; no Lean run."};
}
console.log(JSON.stringify(audit(),null,2));
