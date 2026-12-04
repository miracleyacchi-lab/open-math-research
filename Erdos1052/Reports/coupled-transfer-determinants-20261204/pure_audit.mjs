function extraAudit(){
  const pow=(b,k)=>BigInt(b)**BigInt(k),ck=(x,m)=>{if(!x)throw Error(m)};
  let seed=10522026120417n;
  const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
  const counts={pureGapRationals:0,positiveSignExclusions:0,upperLeafGaps:0,lowerLeafGaps:0,groupMultiplicityProfiles:0,distinctEffectiveExponents:0,allParityThresholdCases:0,selectedProductThresholdCases:0,forcedLeafNumericControls:0};
  // All rational comparisons are cross-multiplied. x=N/D, 0<x<=1/8,
  // S=x^3/(1-x^2), 1-S=A/B.
  for(let i=0;i<25000;i++){
    const N=BigInt(1+rnd(2000)),D=8n*N+BigInt(rnd(50000)),B=D*(D*D-N*N),A=B-N*N*N;
    ck(A>0n&&63n*N*N<=D*D-N*N,"S <= x/63");
    ck((D+N)*A>D*B,"positive leading sign");counts.positiveSignExclusions++;
    ck((D+N)*(D-N)*B<D*D*A,"upper F < 1/(1-x)");counts.upperLeafGaps++;
    ck((D+N)*A*(3n*D-2n*N)>3n*D*D*B,"lower F > 1/(1-2x/3)");counts.lowerLeafGaps++;
    counts.pureGapRationals++;
  }
  // Check exact grouping and count of distinct effective-exponent vectors, with arbitrary multiplicities.
  for(let it=0;it<2200;it++){
    const r=1+rnd(6),m=Array.from({length:r},()=>1+rnd(4)),selected=Array.from({length:r},()=>rnd(2)===0);selected[r-1]=true;
    let v=[[]],G=1,J=1;
    for(let i=0;i<r;i++){
      const opts=selected[i]?[1,...Array.from({length:m[i]-1},(_,j)=>j+1)]:Array.from({length:m[i]+1},(_,j)=>Math.max(0,j-1));
      G*=selected[i]?m[i]:m[i]+1;J*=selected[i]?Math.max(1,m[i]-1):m[i];
      v=v.flatMap(x=>opts.map(j=>[...x,j]));
    }
    const s=new Set(v.map(x=>x.join(",")));
    ck(v.length===G&&s.size===J,"exact distinct effective exponents");counts.groupMultiplicityProfiles++;counts.distinctEffectiveExponents+=s.size;
  }
  // Given X <= both first thresholds, and G2 >= 4, verify the algebra of the
  // all-parity determinant lower bound from the two nonnegative cardinality bounds.
  for(let it=0;it<30000;it++){
    const G=BigInt(4+rnd(1000)),J=BigInt(1+rnd(1000)),P=BigInt(3+rnd(10000)),Q=BigInt(3+rnd(10000));
    const X=BigInt(1+rnd(100000));
    if(28n*X<=P*G&&2n*X<=Q*J){
      // x = (G-2-7X/P), y=J-X/Q, x >= G/4, y >= J/2
      const a=(G-2n)*P-7n*X,b=J*Q-X;
      ck(4n*a>=G*P&&2n*b>=J*Q&&8n*a*b>=G*J*P*Q,"half threshold product");counts.allParityThresholdCases++;
    }
    const k=1+rnd(10),l=1+rnd(10),T2=pow(2,1+rnd(40)+k),T5=pow(2,1+rnd(40)+l),G2=T2/pow(2,k),G5=T5/pow(2,l);
    // P >= T5, Q >= T2 make the product term the smallest of the three.
    const PP=T5+BigInt(rnd(1000)),QQ=T2+BigInt(rnd(1000));
    ck(16n*PP*G2>=28n*G2*G5&&16n*QQ*G5>=2n*G2*G5,"selected prime product thresholds");counts.selectedProductThresholdCases++;
  }
  // Exact tail bound comparisons at every even and odd effective M in a test interval.
  for(let M=3;M<=512;M++){
    const D=pow(2,M),B=D*(D*D-1n),A=B-1n;
    ck((D+1n)*A*(3n*D-2n)>3n*D*D*B,"forced leaf gap");
    // h >= M+2 (odd M), or h >= M+3 (even M without h=M+1).
    const first=M%2===1?M+2:M+3,tail=pow(2,first-1);
    ck(4n*3n*D<=2n*3n*tail,"geometric path parameter <= 2x/3");
    counts.forcedLeafNumericControls++;
  }
  return {status:"PASS",counts,scope:"Exact rational pure-packet gaps, grouping count identities, and abstract integer threshold implications. These are finite regressions, not actual H2 examples or proofs by testing."};
}
console.log(JSON.stringify(extraAudit(),null,2));
