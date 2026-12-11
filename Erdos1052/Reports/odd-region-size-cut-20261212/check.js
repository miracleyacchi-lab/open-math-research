console.log(JSON.stringify((function auditRun(){
 const check=(x)=>{if(!x)throw Error("assertion failed")};
 const mul=(xs)=>xs.reduce((a,b)=>a*b,1n);
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const val=(x,p)=>{let k=0n;while(x%p===0n){x/=p;k++}return k};
 const powerGE=(b,e,x)=>{if(e>=BigInt(x.toString(2).length))return true;return b**e>=x};
 const counts={cuts:0,hub_cuts:0,prefixes:0,relaxed:0,upn:0};
 function test(z,B,U,Y){
   z=z.slice().sort((a,b)=>a<b?-1:a>b?1:0);const k=z.length, K=BigInt(k),C=B*(K+1n);
   let A=mul(z.map(x=>x+1n)), Z=mul(z);
   check(A*B===2n**Y*U*Z&&A>Z&&A<2n*Z&&gcd(B,U)===1n&&B%2n===1n&&U%2n===1n);
   check(K<=Y&&2n**(K-1n)*U<B);
   let P=1n,Q=1n,D=B,H=0n;
   for(let j=0;j<k;j++){
      const x=z[j],m=BigInt(k-j), diff=2n**Y*U*P-B*Q;
      check(diff>=2n**H&&diff%2n**H===0n);
      check(x<=m*(D+1n)&&powerGE(C,2n**BigInt(j), (x+1n)/2n));
      if(j===k-1)check(x<=D&&powerGE(C,2n**BigInt(j),x*(K+1n)));
      P*=x;Q*=x+1n;H+=val(x+1n,2n);D=B*Q/2n**H;
      check(powerGE(C,2n**BigInt(j+1),D*(K+1n)));
   }
   check(H===Y&&D===U*Z);
   const b=BigInt(B.toString(2).length-1);
   check(powerGE(B*(b+2n),2n**b,z[k-1]));
 }
 function visit(z,start,k){
   if(!k){const A=mul(z.map(x=>x+1n)),Z=mul(z);if(A>=2n*Z)return;
     const d=gcd(A,Z),Y=val(A/d,2n);test(z,Z/d,A/d/2n**Y,Y);
     counts.relaxed++;counts.prefixes+=z.length;return;}
   for(let x=start;x<=23n;x+=2n)visit([...z,x],x,k-1);
 }
 for(let k=1;k<=5;k++)visit([],3n,k);
 function factor(n){const f=[];for(let p=2n;p*p<=n;p=p===2n?3n:p+2n)if(n%p===0n){const e=val(n,p);n/=p**e;f.push([p,e]);}if(n>1n)f.push([n,1n]);return f;}
 for(const n of [6n,60n,90n,87360n,146361946186458562560000n]){
   const f=factor(n),x=f.map(([p,e])=>p**e),k=f.length;check(mul(x)===n&&mul(x.map(y=>y+1n))===2n*n);counts.upn++;
   const owner=f.map(([p,e],i)=>{let j=i;while(f[j][0]!==2n&&f[j][1]===1n){const pp=f[j][0],sup=x.map((v,h)=>[v,h]).filter(([v])=>(v+1n)%pp===0n);check(sup.length===1);j=sup[0][1];}return j;});
   for(let mask=1;mask<2**(k-1);mask++){
      const A=f.map((_,i)=>i).filter(i=>i>0&&(mask&(1<<(i-1))));const inside=i=>A.includes(i);
      let B=1n,U=1n,Y=0n;
      for(let s=0;s<k;s++)for(let t=0;t<k;t++){if(inside(s)===inside(t))continue;const w=val(x[s]+1n,f[t][0]);if(inside(t))B*=f[t][0]**w;else if(t===0)Y+=w;else U*=f[t][0]**w;}
      test(A.map(i=>x[i]),B,U,Y);counts.cuts++;
      if(A.every(i=>inside(owner[i]))&&owner.every((o,i)=>inside(o)===inside(i)))counts.hub_cuts++;
   }
 }
 return counts;
})()));
