const MOD=1009,Y=34,q=85,S=5,s=3,colors=2;
function mod(x){return ((x%MOD)+MOD)%MOD}
function inv(x){let a=1;for(let k=MOD-2;k;k>>=1,x=mod(x*x))if(k&1)a=mod(a*x);return a}
function solver(M,z,wantRank){
 const A=M.map((v,i)=>v.concat(z[i])), piv=[];let rank=0, n=M[0].length;
 for(let j=0;j<n&&rank<A.length;j++){
  let i=rank;while(i<A.length&&!mod(A[i][j]))i++;if(i===A.length)continue;
  [A[rank],A[i]]=[A[i],A[rank]];const h=inv(mod(A[rank][j]));for(let k=j;k<=n;k++)A[rank][k]=mod(A[rank][k]*h);
  for(let i=0;i<A.length;i++)if(i!==rank) {const d=A[i][j];for(let k=j;k<=n;k++)A[i][k]=mod(A[i][k]-d*A[rank][k]);}
  piv.push(j);rank++;
 }
 if(wantRank)return rank;
 if(rank!==A.length)throw Error("dependent anchor evaluations");
 const w=Array(n).fill(0);for(let i=0;i<rank;i++)w[piv[i]]=A[i][n];return w;
}
for(let seed=1;seed<50;seed++){
 try{
  const data=Array.from({length:colors},()=>Array.from({length:Y},()=>[]));let z=seed, leakage=0;
  const rand=()=>{z^=z<<13;z^=z>>>17;z^=z<<5;return (z>>>0)%MOD};
  for(let d=0;d<2;d++){
   const slots=Array.from({length:q},(_,j)=>{const a=d*q+j,t=Math.floor(a/Y);return {p:a%Y,t,col:t%colors}});
   const targets=[...new Set(slots.map(x=>x.t))], W=Array.from({length:S},()=>Array.from({length:s},rand));
   const first=d===0?0:17;const cross=new Map();
   const edge=[[0,1],[0,2],[1,0],[1,2],[2,0],[2,1]];
   const spec=[[first,targets[0]],[first,targets[2]],[first+1,targets[0]],[first+1,targets[2]],[first+2,targets[0]],[first+2,targets[1]]];
   spec.forEach(([p,t],i)=>cross.set(p+":"+t,edge[i]));
   for(const {p,t,col} of slots){
    const e=cross.get(p+":"+t);let r=Array(S).fill(0);
    if(e){for(const i of targets)if(i%colors===col)r[i]=mod(W[i][e[0]]-W[i][e[1]]);}
    else{
     const own=slots.filter(x=>x.col===col&&x.p===p).map(x=>x.t);
     const x=solver([Array(s).fill(1),...own.map(j=>W[j])],[0,...own.map(j=>+(j===t))],false);
     for(const i of targets)if(i%colors===col){r[i]=mod(W[i].reduce((a,v,j)=>a+v*x[j],0));if(!own.includes(i)&&r[i])leakage++;}
    }
    data[col][p].push(r.filter((v,i)=>i%colors===col));
   }
  }
  let rank=0;for(let col=0;col<colors;col++)for(const A of data[col])rank+=solver(A,A.map(()=>0),true);
  if(rank===S*Y){console.log(JSON.stringify({seed,rank,expected:S*Y,coloredBlocks:Y*colors,nonzeroUnownedAnchorEffects:leakage,MOD}));break;}
 }catch(e){if(seed===49)throw e;}
}
