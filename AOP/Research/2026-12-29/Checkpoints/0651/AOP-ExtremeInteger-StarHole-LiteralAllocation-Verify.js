
function verifyExtremeAllocation(R){
 const {t,A,sp,D,h,J,e,u,pieces,holes,assignment}=R,mod=(x,m)=>(x%m+m)%m;
 if(h!==A-1-sp||J!==A*h||e!==A*(t*(A-1)-sp)||u*t!==e)throw Error("counts");
 const initial=new Map(),stars=new Map(),F=Array(D*t).fill(0),H=new Map(),rows=new Set(),assigned=new Set();
 const key=(a,i,j,k)=>[a,i,j,k].join(","),star=(a,l,j)=>[a,l,j].join(",");
 for(let a=0;a<D;a++)for(let p of pieces){if(p.delta<=0||p.delta>=D||p.dest<0||p.dest>=t)throw Error("offset");
   let b=mod(a+p.delta,D),l=b*t+p.dest,K=star(a,l,p.j);
   for(let k of p.k){let off=mod(p.i-k,A);if(off<1||p.j===0&&off<=sp)throw Error("not base residue");
      let I=key(a,p.i,p.j,k);if(initial.has(I))throw Error("duplicate initial");
      initial.set(I,l);
      if(a===0&&p.j===0)H.set(l,(H.get(l)||0)+1);
      else {F[l]++;if(stars.has(K)&&stars.get(K)!==p.i)throw Error("star conflict");stars.set(K,p.i)}
   }
 }
 if(initial.size!==D*e||Array.from(H.values()).reduce((x,y)=>x+y,0)!==J)throw Error("base count");
 for(let a=0;a<D;a++)for(let i=0;i<A;i++)for(let j=0;j<t;j++)for(let k=0;k<A;k++)if(k!==i&&!(j===0&&mod(i-k,A)<=sp)){if(!initial.has(key(a,i,j,k)))throw Error("missing residue")}
 if(JSON.stringify([...H.entries()].sort())!==JSON.stringify(holes.slice().sort()))throw Error("holes");
 for(let z of assignment){let {alpha:a,l,i,k,j}=z,b=Math.floor(l/t),row=a+","+k,K=star(a,l,j);
   if(a<=0||a>=D||b===a||j!==0||mod(i-k,A)<1||mod(i-k,A)>sp||rows.has(row)||!H.get(l))throw Error("bad assignment");
   if(stars.has(K)&&stars.get(K)!==i)throw Error("replacement star conflict");
   stars.set(K,i);rows.add(row);H.set(l,H.get(l)-1);F[l]++;
   let I=key(a,i,j,k);if(initial.has(I)||assigned.has(I))throw Error("not displaced ordinary");assigned.add(I);
 }
 if(rows.size!==J||[...H.values()].some(x=>x!==0)||F.some(x=>x!==u))throw Error("coverage");
 return {D,J,e,u,totalF:F.reduce((a,b)=>a+b,0),F,rows:rows.size,stars:stars.size,ok:true}
}
