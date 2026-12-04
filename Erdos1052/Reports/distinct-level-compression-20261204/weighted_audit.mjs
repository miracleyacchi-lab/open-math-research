function audit(){
 let seed=721052n;
 const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
 const abs=x=>x<0n?-x:x,sum=a=>a.reduce((x,y)=>x+y,0n),ceil=(a,b)=>(a+b-1n)/b,ck=(v,m)=>{if(!v)throw Error(m)};
 const counts={weightedBoxes:0,uniformSecondaryBoxes:0,repeatedAnchors:0,signedOffsets:0,largeExactRationalChecks:0,weightedDegreeChecks:0,gcdThresholdChecks:0,localGcdControls:0,aggregateGcdControls:0};
 for(let a=0;a<500;a++){
   const m=BigInt(20+rnd(5000)),l=1+rnd(4),levels=[m];
   while(levels.length<l){const z=1n+BigInt(rnd(Number(m)-1));if(!levels.includes(z))levels.push(z)}
   const mult=levels.map((x,i)=>BigInt(i===0?1+rnd(40):1+rnd(4)));
   const W=sum(levels.map((x,i)=>x*mult[i])),n=W+BigInt(rnd(2000)),k=sum(mult),kp=k-mult[0];
   for(const uniform of [false,true]){
    const Q=levels.slice(1).map((x,i)=>ceil(64n*(uniform?kp:BigInt(l-1)*mult[i+1])*n,W));
    const maxQ=Q.reduce((a,b)=>a*b,1n);
    let q=1n,J;
    for(;q<=m&&q<=maxQ;q++){
      const js=levels.map(x=>(2n*q*x+m)/(2n*m));
      if(levels.slice(1).every((x,i)=>abs(q*x-m*js[i+1])*Q[i]<m)){J=js;break}
    }
    ck(J!==undefined&&J[0]===q&&q<=maxQ,"box denominator");
    const u=m/q,D=sum(J.map((x,i)=>x*mult[i])),offs=levels.map((x,i)=>x-J[i]*u);
    const S=sum(offs.map((x,i)=>abs(x)*mult[i])),weightedErr=sum(levels.map((x,i)=>mult[i]*abs(q*x-m*J[i])));
    ck(64n*n*weightedErr<=m*W,"weighted error");
    ck(64n*n*m*D<=64n*n*q*W+m*W,"weighted degree");
    ck(64n*n*q*S<=m*W+64n*n*q*D,"weighted offset");
    if(uniform){
      ck(kp===0n?q===1n:Q.every(x=>x===ceil(64n*kp*n,W)),"uniform secondary count");
      counts.uniformSecondaryBoxes++;
    }else{
      // Mixed precision denominators need not individually be bounded by the uniform denominator.
      ck(kp===0n||sum(Q)*W<=64n*BigInt(l-1)*kp*n+BigInt(l-1)*W,"mixed box sum");
      counts.weightedBoxes++;
    }
    counts.weightedDegreeChecks++;if(mult[0]>1n)counts.repeatedAnchors++;
    counts.signedOffsets+=offs.filter(x=>x<0n).length;
   }
 }
 for(let i=0;i<4000;i++){
   const q=1n+BigInt(rnd(100)),s=1n+BigInt(rnd(30)),t=1n+BigInt(rnd(20)),B=1n+BigInt(rnd(1500));
   const m=256n*t*q*(B+2n*q*s)+BigInt(rnd(100000)),W=m*s,n=t*W;
   ck(m*m*W>=128n*n*q*(m*B+2n*q*W),"threshold");
   const u=m/q,z=(2n*n+u)/(2n*u),r=n-z*u;
   const den=64n*n*q*m,Lnum=B*den+2n*q*W*(den/m)+m*m*W;
   const Dden=64n*n*m,Dnum=64n*n*q*W+m*W;
   ck((u-3n)*den>=Lnum,"rational Cauchy bound");
   ck(128n*z*Lnum<=9n*W*den,"rational first term");
   ck(64n*Dnum*u<=65n*W*Dden,"rational degree-times-scale");
   ck(64n*Dnum<=W*Dden,"rational degree small");
   const costnum=z*Lnum*Dden+Dnum*(abs(r)+1n)*den;
   ck(32n*costnum<=19n*W*den*Dden,"rational resultant cost");
   counts.largeExactRationalChecks++;
 }
 for(let i=0;i<4000;i++){
   const B=1n+BigInt(rnd(1000)),d=1n+BigInt(rnd(100)),t=1n+BigInt(rnd(50));
   const g=8n*t*B+BigInt(rnd(10000)),W=g*d,n=t*W+BigInt(rnd(10));
   if(g*W<8n*n*B)continue;
   const z=(2n*n+g)/(2n*g),r=n-z*g;
   ck(g>=B+3n&&16n*z*B<=3n*W,"gcd norm");
   ck(16n*d*(abs(r)+1n)<=10n*W,"gcd remainder");
   ck(16n*(z*B+d*(abs(r)+1n))<=13n*W&&13n*W<16n*(W-1n),"gcd contradiction");
   counts.gcdThresholdChecks++;
 }
 for(let i=0;i<10000;i++){
   const H=1n+BigInt(rnd(1000)),k=1n+BigInt(rnd(Number(H))),C=1n+BigInt(rnd(100)),e=1n+BigInt(rnd(100000));
   const D=k*C,B=H+BigInt(rnd(Number(H)+1));
   ck(8n*e*B*D<=16n*C*e*H*H,"normalized gcd aggregate");
   counts.aggregateGcdControls++;
 }
 const pow=(b,n)=>BigInt(b)**BigInt(n),gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 function fac(n){let a=[];for(let d=2n;d*d<=n;d+=(d===2n?1n:2n))while(n%d===0n){a.push(d);n/=d}if(n>1n)a.push(n);return a}
 for(const beta of [2,5])for(let n=1;n<=(beta===2?23:11);n++){
   let z=pow(beta,n)+1n;while(z%BigInt(7-beta)===0n)z/=BigInt(7-beta);
   let seen=new Set(),all=[],ok=true;
   for(const p of fac(z)){let rows=[];function add(x){if(seen.has(x.toString())){ok=false;return}seen.add(x.toString());let a=0n,b=0n,y=x+1n;while(y%BigInt(beta)===0n){y/=BigInt(beta);a++}while(y%BigInt(7-beta)===0n){y/=BigInt(7-beta);b++}rows.push({x,a,b});for(const child of fac(y))add(child)}add(p);all.push(rows)}
   if(!ok||sum(all.flat().map(x=>x.a))>BigInt(n))continue;
   for(const rows of all){
     let W=sum(rows.map(x=>x.a)),G=rows.reduce((g,x)=>gcd(g,x.a),0n),B=BigInt(rows.length)+BigInt(beta===2?3:1)*sum(rows.map(x=>x.b));
     let Fnum=rows.reduce((a,x)=>a*(x.x+1n),1n),Fden=rows.reduce((a,x)=>a*x.x,1n);
     if(W>0n&&Fnum<2n*Fden){ck(G*W<8n*BigInt(n)*B,"actual gcd bound");counts.localGcdControls++}
   }
 }
 return {status:"PASS",counts,scope:"Exact mixed-box, rational threshold and gcd implication regressions; small local closures are not global H2 solutions.",correction:"An initial assertion bounding each mixed-precision denominator by the uniform denominator was false. The final proof uses the uniform construction separately; the mixed construction uses its own product bound."};
}
console.log(JSON.stringify(audit(),null,2));
