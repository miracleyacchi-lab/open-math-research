// Reproduce with node five_audit.mjs
function auditFive(){
 const ck=(v,m)=>{if(!v)throw Error(m)},abs=x=>x<0n?-x:x;
 const counts={eligibleSources:0,rejectedSources:0,thresholdCuts:0,arbitraryCuts:0,integerGap:0,rankBounds:0,groupedBounds:0,equalityShapeChecks:0,universalIntegerImplications:0};
 const rows=[];
 function fac(n){let a=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){if(n%p)continue;let k=0;while(n%p===0n){n/=p;k++}a.push([p,k])}if(n>1n)a.push([n,1]);return a}
 function build(e){
   const nodes=[],seen=new Set();
   function rec(p){if(p===2n||p===5n||seen.has(String(p)))throw Error("collision");seen.add(String(p));let h=0,w=0,ch=[];
     for(let [q,k]of fac(p+1n)){if(q===2n)h=k;else if(q===5n)w=k;else{if(k!==1)throw Error("collision");ch.push(rec(q))}}
     ck(p+1n===2n**BigInt(h)*5n**BigInt(w)*ch.reduce((a,j)=>a*nodes[j].p,1n),"actual node");
     nodes.push({p,h,w,ch});return nodes.length-1;
   }
   try{let roots=[];for(let [p,k]of fac((5n**BigInt(e)+1n)/2n)){if(k!==1||p===5n)return null;roots.push(rec(p))}
     return{nodes,roots};
   }catch(err){if(err.message==="collision")return null;throw err}
 }
 function check(nodes,roots,e,T,select=null){
   const Q=5n**BigInt(T);let R=1n,c=0,Hv=0,Wv=0,Hd=0,Wd=0;
   function hide(i){Hd+=nodes[i].h;Wd+=nodes[i].w;nodes[i].ch.forEach(hide)}
   function visit(i){let v=nodes[i];if(select?select.has(i):v.w>=T){ck(v.w>=T,"cut height");c++;hide(i);return -1n}
     Hv+=v.h;Wv+=v.w;return 2n**BigInt(v.h)*5n**BigInt(v.w)*v.ch.reduce((a,j)=>a*visit(j),1n)-1n;}
   for(let i of roots)R*=visit(i);
   ck((2n*R-1n)%Q===0n&&2n*R!==1n,"congruence gap");
   ck(abs(R)<=2n**BigInt(Hv+c)*5n**BigInt(Wv),"norm");
   ck(Q-1n<=2n*abs(R),"gap");
   ck((Q-1n)*2n**BigInt(Hd-c)*5n**BigInt(Wd)<2n*5n**BigInt(e),"cross-multiplied inequality");
   ck(T+Wd<=e,"exact five rank");
   if(!select)ck(Wd>=nodes.filter(v=>v.w>=T).reduce((a,v)=>a+v.w,0),"contains all high");
   if(T+Wd===e){ck(Hd-c<=1,"saturation shape");counts.equalityShapeChecks++}
   counts.integerGap++;
 }
 for(let e=1;e<=23;e++){
   const cfg=build(e);if(!cfg){counts.rejectedSources++;continue}
   let {nodes,roots}=cfg,H=nodes.reduce((a,v)=>a+v.h,0),W=nodes.reduce((a,v)=>a+v.w,0);
   if(2n**BigInt(H)*5n**BigInt(W)>=5n**BigInt(e)){counts.rejectedSources++;continue}
   ck((5n**BigInt(e)+1n)*nodes.reduce((a,v)=>a*(v.p+1n),1n)===2n**BigInt(H+1)*5n**BigInt(W)*nodes.reduce((a,v)=>a*v.p,1n),"cancellation");
   const X=e-W;ck(X>=1,"positive deficit");counts.eligibleSources++;
   let ws=nodes.map(v=>v.w).filter(w=>w>0).sort((a,b)=>b-a);
   for(let T=1;T<=e;T++){check(nodes,roots,e,T);counts.thresholdCuts++}
   for(let i=0;i<nodes.length;i++)if(nodes[i].w>0){check(nodes,roots,e,nodes[i].w,new Set([i]));counts.arbitraryCuts++}
   let sum=0;for(let k=0;k<ws.length;k++){sum+=ws[k];ck(sum+ws[k]<=e,"rank sum");ck(ws[k]<=Math.floor(e/(k+2)),"rank max");counts.rankBounds++}
   let m=new Map();for(let w of ws)m.set(w,(m.get(w)||0)+1);
   let J=1n;for(let n of m.values())J*=BigInt(n+1);
   ck(BigInt(e)<=BigInt(X)*J&&J<=2n**BigInt(ws.length),"grouped deficit");counts.groupedBounds++;
   rows.push({e,H,W,X,positive:ws.length,vertices:nodes.length});
 }
 // Verify the numerical implication in exact integers, not by approximating logs.
 for(let T=1;T<=12;T++)for(let e=T;e<=72;e++)for(let w=0;w<=e;w++)for(let h=0;h<=8;h++){
   if((5n**BigInt(T)-1n)*5n**BigInt(w)*2n**BigInt(h)<2n*5n**BigInt(e)){
     ck(T+w<=e,"all-rank integer consequence");if(T+w===e)ck(h<=1,"exact equality");
     counts.universalIntegerImplications++;
   }
 }
 return {status:"FIVE_FRONTIER_EXACT_CHECKS_PASSED",counts,rows,scope:"Complete small local five-source closures and arithmetic inequalities only; not exact H2 solutions."}
}
console.log(JSON.stringify(auditFive(),null,2));
