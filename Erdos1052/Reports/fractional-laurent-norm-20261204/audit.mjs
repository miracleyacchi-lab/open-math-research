// Exact integer audit. Run: node audit.mjs
function audit(){
 let seed=20261204, counts={synthetic:0,unique_minimum:0,nonunique_criterion:0,criterion_failures:0,zero_resultant_controls:0,independent_modular_checks:0,local_source_forests:0,actual_root_tests:0,nearest_error_checks:0,degree_free_budget_checks:0};
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const pw=(b,e)=>{if(e<0)throw Error("negative power");return b**BigInt(e)};
 const v2=x=>{if(!x)throw Error("zero valuation");let c=0;while(x%2n===0n){x/=2n;c++}return c};
 const chk=(v,m)=>{if(!v)throw Error(m)};
 function det(A){A=A.map(r=>r.slice());let d=1n,s=1n,N=A.length;for(let k=0;k<N-1;k++){let i=k;while(i<N&&!A[i][k])i++;if(i===N)return 0n;if(i!==k){[A[i],A[k]]=[A[k],A[i]];s=-s}let p=A[k][k];for(let i=k+1;i<N;i++){for(let j=k+1;j<N;j++){let v=A[i][j]*p-A[i][k]*A[k][j];chk(v%d===0n,"Bareiss");A[i][j]=v/d}A[i][k]=0n}d=p}return s*A[N-1][N-1]}
 function detMod(A,p){A=A.map(r=>r.map(x=>Number((x%BigInt(p)+BigInt(p))%BigInt(p))));let D=1;for(let k=0;k<A.length;k++){let i=k;while(i<A.length&&!A[i][k])i++;if(i===A.length)return 0;if(i!==k){[A[i],A[k]]=[A[k],A[i]];D=(p-D)%p}let x=A[k][k],inv=1;while(inv*x%p!==1)inv++;D=D*x%p;for(let j=k+1;j<A.length;j++){let t=A[j][k]*inv%p;for(let l=k;l<A.length;l++)A[j][l]=(A[j][l]-t*A[k][l]%p+p)%p}}return D}
 function ideals(v){let A=[{h:v.h,w:v.w,j:v.j,s:1n}];for(let c of v.cs){let B=ideals(c);A=A.flatMap(a=>B.map(b=>({h:a.h+b.h,w:a.w+b.w,j:a.j+b.j,s:a.s*b.s})))}return [{h:0,w:0,j:0,s:-1n},...A]}
 function evalTree(v){return pw(2n,v.h)*pw(5n,v.w)*v.cs.reduce((x,c)=>x*evalTree(c),1n)-1n}
 function total(v){return v.cs.reduce((a,c)=>{let b=total(c);return {h:a.h+b.h,w:a.w+b.w,j:a.j+b.j,N:a.N+b.N}}, {h:v.h,w:v.w,j:v.j,N:1})}
 function minRec(v,n,q){let subs=v.cs.map(c=>minRec(c,n,q)),z=q*v.h-n*v.j+subs.reduce((a,b)=>a+b.min,0),num=subs.reduce((a,b)=>a*b.count,1);return z<0?{min:z,count:num}:z>0?{min:0,count:1}:{min:0,count:num+1}}
 function pgcd(a,b){while(b){let c=a;const deg=x=>x.toString(2).length-1;while(c&&deg(c)>=deg(b))c^=b<<BigInt(deg(c)-deg(b));[a,b]=[b,c]}return a}
 function run(v,n,q,actual=false){
   let I=ideals(v),T=total(v),r=minRec(v,n,q),m=Math.min(...I.map(x=>q*x.h-n*x.j)),min=I.filter(x=>q*x.h-n*x.j===m);
   chk(r.min===m&&r.count===min.length,"minimum recurrence");
   let g=gcd(n,q),n0=n/g,q0=q/g,lead=0n,base=min[0];
   for(let x of min){chk((x.j-base.j)%q0===0,"tied exponent");let z=((x.j-base.j)/q0%g+g)%g;lead^=1n<<BigInt(z)}
   let good=pgcd(lead,(1n<<BigInt(g))|1n)===1n;
   if(T.h<n0){chk(min.length===1,"height guarantee");chk(good,"unique leading")}
   if(min.length===1)counts.unique_minimum++;else if(good)counts.nonunique_criterion++;else counts.criterion_failures++;
   let P=Array(T.j+1).fill(0n);
   for(let x of I)P[T.j-x.j]+=x.s*pw(2n,x.h)*pw(5n,x.w);
   chk(P.reduce((x,y)=>x+y,0n)===evalTree(v),"evaluation");
   let M=Array.from({length:q},()=>Array(q).fill(0n));
   for(let i=0;i<q;i++)for(let j=0;j<P.length;j++){let t=i+j,k=Math.floor(t/q);M[t%q][i]+=P[j]*(-1n)**BigInt(k)*pw(2n,n*k)}
   let D=det(M);
   for(let mod of [101,103,107]){chk(Number((D%BigInt(mod)+BigInt(mod))%BigInt(mod))===detMod(M,mod),"modular determinant");counts.independent_modular_checks++}
   if(good){chk(D!==0n,"nonzero");chk(v2(D)===n*T.j+m,"exact valuation");
     let plus=0,minus=0;function walk(x){let z=q*x.h-n*x.j;plus+=Math.max(z,0);minus+=Math.abs(z);x.cs.forEach(walk)}walk(v);
     let odd=abs(D)/pw(2n,v2(D));let cap=pw(2n,plus-m)*pw(5n,q*T.w)*pw(BigInt(I.length),q);
     chk(odd<=cap&&plus-m<=minus,"norm cap");
     if(actual){let p=evalTree(v);chk((pw(2n,n)+1n)%p===0n&&odd%p===0n,"root divides norm");counts.actual_root_tests++}
   }else if(D===0n)counts.zero_resultant_controls++;
 }
 function tree(N){let v={h:1+rnd(6),w:rnd(3),j:0,cs:[]};for(let j=1;j<N;j++){let list=[];function walk(x){list.push(x);x.cs.forEach(walk)}walk(v);list[rnd(list.length)].cs.push({h:1+rnd(6),w:rnd(3),j:0,cs:[]})}return v}
 function marks(v,n,q,random){v.j=random?rnd(5):Math.floor((2*q*v.h+n)/(2*n));v.cs.forEach(c=>marks(c,n,q,random))}
 for(let i=0;i<500;i++){let v=tree(1+rnd(7)),H=total(v).h,n=i%2?1+rnd(36):H+1+rnd(12),q=1+rnd(9);marks(v,n,q,i%3===0);run(v,n,q);counts.synthetic++}
 // A true failure of nonvanishing without the minimum criterion: synthetic
 // two-node tree with both qh=nj, w=0, at q=3,n=6. f=U^2-U-1
 // is not necessarily zero. Search a deliberately wider collection of ties.
 for(let i=0;i<160;i++){let q=2+rnd(7),n=q*(1+rnd(5)),v=tree(1+rnd(6));marks(v,n,q,false);run(v,n,q);counts.synthetic++}
 // Deterministic example of a nonunique minimum with invertible leading form:
 // root h=2,j=1, child h=2,j=1, n=6,q=3. L=1+Y+Y^2;
 // gcd(L,Y^3+1) is nontrivial, so not a claimed positive example.
 // q=4,n=8: same L is coprime to Y^4+1 (odd three terms).
 run({h:2,w:0,j:1,cs:[{h:2,w:0,j:1,cs:[]}]},8,4);counts.synthetic++;
 // Exact local source closure, with all ordinary primes and valuations by trial division.
 function fac(x){let a=[];for(let d=2;d*d<=x;d=d===2?3:d+2){if(x%d===0){let k=0;while(x%d===0){x/=d;k++}a.push([d,k])}}if(x>1)a.push([x,1]);return a}
 for(let n=1;n<=28;n++){let seen=new Set(),ok=true;function make(p){if(seen.has(p)){ok=false;return {h:1,w:0,j:0,cs:[]}}seen.add(p);let f=fac(p+1),h=f.find(x=>x[0]===2)?.[1]||0,w=f.find(x=>x[0]===5)?.[1]||0,cs=[];for(let [r,k] of f)if(r!==2&&r!==5){if(k!==1)ok=false;cs.push(make(r))}return {h,w,j:0,cs}}
 let roots=[];for(let [p,k] of fac(2**n+1))if(p!==5){if(k!==1)ok=false;roots.push(make(p))}
 if(!ok)continue;counts.local_source_forests++;
 for(let v of roots)for(let q=1;q<=8;q++){marks(v,n,q,false);run(v,n,q,true)}
 }
 // Weighted nearest-integer residual and mass rearrangement checks.
 for(let i=0;i<3000;i++){let n=1+rnd(400),h=1+rnd(n),q=1+rnd(100),j=Math.floor((2*q*h+n)/(2*n));chk(2*Math.abs(q*h-j*n)<=n,"nearest");counts.nearest_error_checks++;
 let T=1+rnd(8),M=1+rnd(20),B=1+rnd(20),N=1+rnd(4*T*M*B+10),mass=1+rnd(1000),err=rnd(100);
 if(N<=2*T*mass&&mass<=M*B+err&&4*T*err<=N)chk(N<=4*T*M*B,"aggregate");counts.degree_free_budget_checks++}
 return counts
}
console.log(JSON.stringify(audit(), null, 2));
