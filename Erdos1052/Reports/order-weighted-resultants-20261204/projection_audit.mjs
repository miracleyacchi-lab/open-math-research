function extra(){
 let s=202612041643n;const rand=n=>{s=(1664525n*s+1013904223n)%4294967296n;return Number((s>>7n)%BigInt(n))};
 const pow=(b,k)=>BigInt(b)**BigInt(k),abs=x=>x<0n?-x:x,ck=(x,m)=>{if(!x)throw Error(m)},gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const c={modularScales:0,nonzeroModPrime:0,actualPrimeDivisors:0,cyclotomicDivisibility:0,primePowerOrders:0,activeNormChecks:0,arbitraryRootControls:0,quadraticConstantChecks:0};
 function factors(x){let a=[];for(let q=2n;q*q<=x;q+=(q===2n?1n:2n))while(x%q===0n){a.push(q);x/=q}if(x>1n)a.push(x);return a}
 function mpow(b,n,p){let x=1n;while(n){if(n&1n)x=x*b%p;b=b*b%p;n>>=1n}return x}
 function ord(b,p){let d=p-1n;for(const q of new Set(factors(d)))while(d%q===0n&&mpow(b,d/q,p)===1n)d/=q;return d}
 function mod(x,q){return (x%q+q)%q}
 function mul(a,b){let x=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)x[i+j]+=a[i]*b[j];return x}
 function ev(a,b){return a.reduceRight((s,x)=>s*b+x,0n)}
 function resultantMod(a,b,q){
   const m=a.length-1,n=b.length-1,N=m+n,A=Array.from({length:N},()=>Array(N).fill(0n));
   for(let i=0;i<n;i++)for(let j=0;j<=m;j++)A[i][i+j]=mod(a[m-j],q);
   for(let i=0;i<m;i++)for(let j=0;j<=n;j++)A[n+i][i+j]=mod(b[n-j],q);
   let d=1n;
   for(let i=0;i<N;i++){let k=i;while(k<N&&A[k][i]===0n)k++;if(k===N)return 0n;if(k!==i){[A[k],A[i]]=[A[i],A[k]];d=-d}
     let r=A[i][i];d=mod(d*r,q);let inv=mpow(r,q-2n,q);
     for(let k=i+1;k<N;k++){const t=mod(A[k][i]*inv,q);for(let j=i;j<N;j++)A[k][j]=mod(A[k][j]-t*A[i][j],q)}
   }return mod(d,q)
 }
 function cyclo(ell,j){const t=pow(ell,j-1),a=Array(Number((ell-1n)*t)+1).fill(0n);for(let k=0n;k<ell;k++)a[Number(k*t)]=1n;return a}
 function process(beta,ell,j,d,rows,actual){
   const gamma=7n-beta,ord0=ord(beta,ell),u=2n*d/pow(ell,j)*ord0;
   ck(2n*d%pow(ell,j)===0n&&gcd(2n*d,u)===2n*d/pow(ell,j)&&mpow(beta,u,ell)===1n,"projection scale");c.modularScales++;
   const N=rows.length,ch=Array.from({length:N},()=>[]),p=[],P=[],E=[],A=[],U=[];
   for(let i=1;i<N;i++)ch[rows[i].par].push(i);
   let R=0n,W=0n;for(let i=N-1;i>=0;i--){
     const b=rows[i].b,w=rows[i].w,k=(2n*b+u)/(2n*u),delta=b-k*u;
     p[i]=pow(beta,b)*pow(gamma,w)*ch[i].reduce((s,x)=>s*p[x],1n)-1n;
     E[i]=(delta<0n?-delta:0n)+ch[i].reduce((s,x)=>s+E[x],0n);
     let a=[pow(beta,delta>0n?delta:0n)*pow(gamma,w)];
     for(const q of ch[i])a=mul(a,P[q]);a=Array(Number(k)).fill(0n).concat(a);a[0]-=pow(beta,E[i]);P[i]=a;
     A[i]=k>0n||ch[i].some(x=>A[x]);U[i]=A[i]?pow(beta,delta>0n?delta:0n)*pow(gamma,w)*ch[i].reduce((s,x)=>s*(A[x]?U[x]:p[x]),1n)+1n:p[i];
     R+=abs(delta);W+=w;ck(ev(P[i],pow(beta,u))===pow(beta,E[i])*p[i],"evaluation");
   }
   if(p[0]%ell===0n)return;
   ck(mod(ev(P[0],1n),ell)===mod(pow(beta,E[0])*p[0],ell),"constant at 1");
   const T=cyclo(ell,j);
   if(P[0].length+T.length<=70){ck(resultantMod(P[0],T,ell)!==0n,"nonzero modular resultant");c.nonzeroModPrime++}
   const paths=[];for(let i=0;i<N;i++)if(A[i]){
     const active=ch[i].filter(x=>A[x]);if(active.length)paths[i]=active[0];else paths[i]=-1;
   }
   let selected=new Set(paths.filter(x=>x!==undefined&&x>=0)),G=1n;
   for(let i=0;i<N;i++)if(A[i]&&!selected.has(i)){let len=0;for(let x=i;x>=0;x=paths[x])len++;G*=BigInt(len+1)}
   const norm=P[0].reduce((s,x)=>s+abs(x),0n);
   ck(norm<=pow(beta,R)*pow(gamma,W)*G,"active path norm");c.activeNormChecks++;
   if(actual){
     ck(mpow(beta,d,p[0])===p[0]-1n&&ord(beta,p[0])===2n*d,"actual order");c.actualPrimeDivisors++;
     ck(ord(mpow(beta,u,p[0]),p[0])===pow(ell,j),"projected order");c.primePowerOrders++;
     let x=mpow(beta,u,p[0]),v=0n;for(let k=T.length-1;k>=0;k--)v=(v*x+T[k])%p[0];ck(v===0n,"primitive polynomial vanishes");c.cyclotomicDivisibility++;
   }else c.arbitraryRootControls++;
 }
 for(let it=0;it<500;it++){
   const beta=rand(2)?2n:5n,ell=[3n,5n,7n,11n].filter(x=>x!==beta)[rand(3)%[3n,5n,7n,11n].filter(x=>x!==beta).length],j=1+rand(2),d=pow(ell,j)*BigInt(1+rand(4)),N=1+rand(6),rows=[];
   for(let i=0;i<N;i++){let b=BigInt(1+rand(20)),w=BigInt(beta===5n?1+rand(3):rand(3));if(beta===2n&&b===1n&&w===0n)b=2n;rows.push({b,w,par:i===0?-1:rand(i)})}
   process(beta,ell,j,d,rows,false)
 }
 for(const beta of [2n,5n])for(let n=1;n<=23;n++){
   if(beta===5n&&n>12)break;
   let Q=pow(beta,n)+1n;while(Q%(7n-beta)===0n)Q/=(7n-beta);
   for(const p of new Set(factors(Q))){
     if(p===2n||p===5n)continue;const seen=new Set(),rows=[];let ok=true;
     function add(x,par){if(seen.has(x.toString())||x===2n||x===5n){ok=false;return}seen.add(x.toString());let y=x+1n,b=0n,w=0n;while(y%beta===0n){b++;y/=beta}while(y%(7n-beta)===0n){w++;y/=(7n-beta)}let i=rows.length;rows.push({b,w,par});for(const q of factors(y))add(q,i)}
     add(p,-1);if(!ok)continue;const d=ord(beta,p)/2n;
     for(const ell of new Set(factors(2n*d)))if(ell!==beta&&ell<=23n){let x=2n*d,j=0;while(x%ell===0n){j++;x/=ell;process(beta,ell,j,d,rows,true)}}
   }
 }
 // z>=15: 3(z-3)^2-28z=3(z-15)^2+44(z-15)+12>0.
 // z>=7: 3(z-1)^2-14z=3(z-7)^2+22(z-7)+10>0.
 for(let n=0n;n<10000n;n++){
   let z=15n+n;ck(3n*(z-3n)**2n-28n*z===3n*n*n+44n*n+12n,"15 cap");
   z=7n+n;ck(3n*(z-1n)**2n-14n*z===3n*n*n+22n*n+10n,"7 cap");c.quadraticConstantChecks+=2;
 }
 return {status:"PASS",counts:c,scope:"Exact finite tests of both-base prime-power projection, active-path norm and quadratic constant identities. Synthetic prime-free trees and local closures are not full H2 solutions."}
}
console.log(JSON.stringify(extra(),null,2));
