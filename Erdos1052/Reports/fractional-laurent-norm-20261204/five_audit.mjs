// Exact five-source audit. Run: node five_audit.mjs
function fiveAudit(){
 let seed=711204, C={synthetic:0,zero_own_sites:0,exact_lower_valuations:0,strict_valuation_gains:0,actual_source_forests:0,actual_root_tests:0,anchor_profiles:0,weighted_anchor_checks:0,aggregate_controls:0};
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n},A=x=>x<0n?-x:x;
 const chk=(b,s)=>{if(!b)throw Error(s)},pw=(b,e)=>b**BigInt(e);
 function det(M){M=M.map(r=>r.slice());let prev=1n,sign=1n,N=M.length;for(let k=0;k<N-1;k++){let i=k;while(i<N&&M[i][k]===0n)i++;if(i===N)return 0n;if(i!==k){[M[k],M[i]]=[M[i],M[k]];sign=-sign}let t=M[k][k];for(let i=k+1;i<N;i++){for(let j=k+1;j<N;j++){let z=M[i][j]*t-M[i][k]*M[k][j];chk(z%prev===0n,"division");M[i][j]=z/prev}M[i][k]=0n}prev=t}return sign*M[N-1][N-1]}
 const walk=(v,f)=>{f(v);v.cs.forEach(c=>walk(c,f))};
 function tree(N){let v={h:rnd(6),w:1+rnd(3),j:0,cs:[]};for(let i=1;i<N;i++){let L=[];walk(v,x=>L.push(x));L[rnd(L.length)].cs.push({h:rnd(6),w:1+rnd(3),j:0,cs:[]})}return v}
 const evalv=v=>pw(5n,v.h)*pw(2n,v.w)*v.cs.reduce((a,c)=>a*evalv(c),1n)-1n;
 function ideal(v){let b=[{h:v.h,w:v.w,j:v.j,s:1n}];for(let c of v.cs)b=b.flatMap(x=>ideal(c).map(y=>({h:x.h+y.h,w:x.w+y.w,j:x.j+y.j,s:x.s*y.s})));return [{h:0,w:0,j:0,s:-1n},...b]}
 function run(v,n,q,actual=false){let J=0,W=0,N=0,S=0,R=0,H=0;walk(v,x=>{J+=x.j;W+=x.w;H+=x.h;N++;let t=q*x.h-n*x.j;S+=Math.max(0,t);R+=Math.abs(t);if(!x.h)C.zero_own_sites++});
 let I=ideal(v),m=Math.min(...I.map(x=>q*x.h-n*x.j)),P=Array(J+1).fill(0n);
 for(let x of I)P[J-x.j]+=x.s*pw(5n,x.h)*pw(2n,x.w);
 chk(P.reduce((a,b)=>a+b,0n)===evalv(v),"evaluation");
 chk(P.every((x,i)=>(x%2n===0n)===(i!==J)),"mod two");
 let M=Array.from({length:q},()=>Array(q).fill(0n));for(let i=0;i<q;i++)for(let j=0;j<P.length;j++){let t=i+j,k=Math.floor(t/q);M[t%q][i]+=P[j]*(-1n)**BigInt(k)*pw(5n,n*k)}
 let D=det(M);chk(D%2n!==0n,"odd determinant");
 let E=n*J+m;chk(E>=0&&D%pw(5n,E)===0n,"valuation bound");
 let L=A(D)/pw(5n,E);chk(L<=pw(5n,S-m)*pw(2n,q*W)*pw(BigInt(I.length),q)&&S-m<=R,"complex norm bound");
 // I <= 2^N and N <= W imply 2^W I <= 5^W.
 chk(pw(2n,W)*BigInt(I.length)<=pw(5n,W),"charge-only norm");
 if(L%5n===0n)C.strict_valuation_gains++;else C.exact_lower_valuations++;
 if(actual){let p=evalv(v);chk((pw(5n,n)+1n)%p===0n&&L%p===0n,"actual norm divisibility");chk(p<=pw(5n,R+q*W),"charge-only root cap");C.actual_root_tests++}
 }
 for(let i=0;i<600;i++){let v=tree(1+rnd(7)),n=1+rnd(30),q=1+rnd(8);walk(v,x=>x.j=i%3===0?rnd(5):Math.floor((2*q*x.h+n)/(2*n)));run(v,n,q);C.synthetic++}
 function fac(x){let a=[];for(let d=2;d*d<=x;d=d===2?3:d+2){if(x%d===0){let k=0;while(x%d===0){x/=d;k++}a.push([d,k])}}if(x>1)a.push([x,1]);return a}
 for(let n=1;n<=13;n++){let seen=new Set(),ok=true;function make(p){if(seen.has(p)){ok=false;return {h:0,w:1,j:0,cs:[]}}seen.add(p);let f=fac(p+1),h=f.find(x=>x[0]===5)?.[1]||0,w=f.find(x=>x[0]===2)?.[1]||0,cs=[];for(let [r,k] of f)if(r!==2&&r!==5){if(k!==1)ok=false;cs.push(make(r))}return {h,w,j:0,cs}}
 let roots=[];for(let [p,k] of fac(5**n+1))if(p!==2){if(k!==1)ok=false;roots.push(make(p))}
 if(!ok)continue;C.actual_source_forests++;
 for(let v of roots)for(let q=1;q<=8;q++){walk(v,x=>x.j=Math.floor((2*q*x.h+n)/(2*n)));run(v,n,q,true)}
 }
 // Use small exact profiles and find a simultaneous Dirichlet denominator by
 // enumeration. This is just a regression of the rounding lemma.
 for(let i=0;i<500;i++){let m=2+rnd(20),k=1+rnd(8),L=Array.from({length:k},()=>1+rnd(m));L[0]=m;let W=L.reduce((a,b)=>a+b,0),n=W+1+rnd(80),K=L.filter(x=>x<m).length,Q=K?Math.ceil(8*n*K/W):2,ds=[...new Set(L.filter(x=>x<m))],q0=1;
 function good(q){return ds.every(h=>Q*Math.min(q*h%m,m-q*h%m)<m)}
 while(!good(q0))q0++;chk(BigInt(q0)<=BigInt(Q)**BigInt(ds.length),"Dirichlet");
 let q=Math.floor((2*n*q0+m)/(2*m)),js=L.map(h=>Math.floor((2*q0*h+m)/(2*m)));
 let R=L.reduce((a,h,j)=>a+Math.abs(q*h-n*js[j]),0);
 chk(q>=1&&2*Math.abs(q*m-n*q0)<=m&&8*R<=5*W&&2*m*q<=3*n*q0,"anchor rounding");
 C.anchor_profiles++;C.weighted_anchor_checks+=k;
 }
 for(let i=0;i<5000;i++){let e=1+rnd(200),H=1+rnd(40),m=1+rnd(e),Q=1+rnd(12),W=1+rnd(e),q=Math.floor((2*e*Q+m)/(2*m)),k=1+rnd(H);
 if(3*W<8*q*H+4&&2*m*q<=3*e*Q&&W<=k*m&&q*H>=1){
  // 3W < 8qH+4 <=12qH.
  chk(m*W<6*e*Q*H&&W*W<6*e*Q*H*H,"local cap");
 }
 C.aggregate_controls++}
 return C
}
console.log(JSON.stringify(fiveAudit(), null, 2));
