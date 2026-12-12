// Additional exact boundary regression; not a proof or actual UPN search.
function replay(){
 let gaps=0,cases=0;
 for(const beta of [2n,3n,5n,7n]){
  for(let N=1n;N<=12n;N++)for(let c=1n;c<=N;c++)for(let d=1n;d<=N;d++)for(let z=-4;z<=4;z++){
   const a=c*beta**BigInt(Math.max(z,0)),b=d*beta**BigInt(Math.max(-z,0));
   if(2n*N*(a>b?a-b:b-a)<b){if(a!==b)throw Error("gap");gaps++}
  }
  for(let h=0;h<=6;h++)for(let k=0;k<=8;k++)for(let v=0;v<=5;v++)for(let d0=1n;d0<=5n;d0++)for(let d1=1n;d1<=5n;d1++){
   const H=beta**BigInt(h),U=beta**BigInt(k),V=beta**BigInt(v),A=H*d0-d1;
   if(A<=0n||(U+d1)%A)continue;
   const p=(U+d1)/A;if(p<3n||H>p+1n)continue;
   for(let d2=1n;d2<=5n;d2++){const E=V*d1-d2;if(E<=0n||E%p)continue;const target=V*A-E/p;if(target<=0n)continue;
    for(let j=0;j<=7;j++)for(let d3=1n;d3<=5n;d3++){const J=beta**BigInt(j),B=J*d2-d3;if(B<=0n||target%B)continue;
     const u=target/B,D=[d0,d1,d2,d3].reduce((a,b)=>a>b?a:b);
     if(u*B*p!==U*V+d2||U>128n*u*u*D**8n)throw Error("boundary");cases++;
    }
   }
  }
 }
 return {gaps,cases};
}
console.log(JSON.stringify(replay()));
