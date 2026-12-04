const audit = function audit(){
 const base=[7,11,13,17,19,23,29,31,37], sum=a=>a.reduce((x,y)=>x+y,0);
 function check(b,msg){if(!b)throw Error(msg);}
 let baseMap=new Map([[0,[]]]);
 for(let p of base){for(let [s,v] of [...baseMap])baseMap.set(s+p,[...v,p]);}
 for(let s=46;s<=141;s++)check(baseMap.has(s),"base interval");
 function sieve(L){let a=new Uint8Array(L+1);for(let p=2;p*p<=L;p++)if(!a[p])for(let j=p*p;j<=L;j+=p)a[j]=1;let ps=[];for(let i=7;i<=L;i++)if(!a[i])ps.push(i);return ps}
 function subset(t){let L=Math.max(37,Math.floor(2*Math.sqrt(t))),ps,S;while(true){ps=sieve(L);S=0;let i=0;while(i<ps.length&&S<t+46)S+=ps[i++];if(S>=t+46){ps=ps.slice(0,i);break}L*=2}let S0=187;for(let p of ps.slice(9)){check(p<=S0-91,"interval overlap");S0+=p}check(S0===S,"sum");let ans=[];for(let i=ps.length-1;i>=9;i--){let p=ps[i];S-=p;if(t>S-46){ans.push(p);t-=p}check(t>=46&&t<=S-46,"reverse interval")}ans.push(...baseMap.get(t));return ans.sort((a,b)=>a-b)}
 function bounds(X){let z=5n**BigInt(X),Y=z.toString(2).length-1,b=1n<<BigInt(Y);return {Y,ok:3n*z>4n*b&&651n*z<1024n*b}}
 function variable(k){let X=36;for(let x=36;x<=36+k;x+=2)if(bounds(x).ok)X=x;return X}
 function construct(k,X){let n=2**k,{Y,ok}=bounds(X);check(ok,"transfer interval");let S=n-Y-3*k-12,pool=subset(S-8),i=0,gs=[],moved=[];for(let target of [Math.floor(S/4),Math.floor(S/3)]){let g=[],v=0;while(v<target){let p=pool[i++];g.push(p);v+=p}let rem=g.filter(p=>p%4===3).length%4;let drop=new Set(g.filter(p=>p%4===3).slice(0,rem));moved.push(...drop);g=g.filter(p=>!drop.has(p));check(g.filter(p=>p%4===3).length%4===0,"mod5 count");gs.push(g)}gs.push([3,5,...moved,...pool.slice(i)]);let all=gs.flat();check(new Set(all).size===all.length&&sum(all)===S,"distinct exact sum");return {n,Y,gs}}
 function dist(hs,q,n){let v=0;for(let h of hs){let r;if(Number.isSafeInteger(q*h))r=(q*h)%n;else r=Number((BigInt(q)*BigInt(h))%BigInt(n));v+=Math.min(r,n-r)}check(Number.isSafeInteger(v),"sum exact");return v}
 let profiles=[],qChecks=0,thresholdTrees=0,labelChecks=0;
 for(let k of [12,16,18,20,22,26,33])for(let X of k<18?[36]:[36,variable(k)]){
  let {n,Y,gs}=construct(k,X),rows=[],roots=[],allnodes=[],sumH=0,sumW=0;
  for(let i=0;i<3;i++){let hs=gs[i],m=hs.length,M=Math.max(...hs),S=sum(hs),H=S+k+(i===2?8:2),W=i===2?X:0,L=H+(W?(5n**BigInt(W)).toString(2).length:0),dense=m>2&&m*m>42*M+4*m,target=L<=n&&S+m>=L&&2*S>=L;sumH+=H;sumW+=W;let Q=Math.ceil(n/m),qs=(X===36&&k<=22)?Array.from({length:Q},(_,j)=>j+1):[...new Set([1,2,3,Math.max(1,Math.floor(n/(2*M))),Math.max(1,Math.floor(n/(2*M))+1),Math.max(1,Q-1),Q,Q+1,2*Q,n])];let min=Infinity;for(let q of qs){let margin=dist(hs,q,n)+q*m-L;min=Math.min(min,margin);if(dense&&target)check(margin>=0,"norm bound");qChecks++}if(dense&&target)thresholdTrees++;rows.push({m,M,S,H,W,L,dense,target,min});
  if(k<=16){let leaves=hs.map(h=>(1n<<BigInt(h))-1n);if(i===2)leaves.push(3n);let r=2n*5n**BigInt(i===2?X-1:0)*leaves.reduce((a,b)=>a*b,1n)-1n;let nodes=[...leaves,r];if(i===2){r=10n*r-1n;nodes.push(r);r=8n*r-1n;nodes.push(r)}for(let j=0;j<=k;j++){r=2n*r-1n;nodes.push(r)}check(r%BigInt(4*n)===1n,"root residue");check(nodes.every(p=>p%5n!==0n),"five free labels");roots.push(r);allnodes.push(...nodes);labelChecks+=nodes.length}
  }check(sumH===n-Y&&sumW===X,"global transfer");
  if(k<=16){check(new Set(allnodes).size===allnodes.length,"label distinct");check(allnodes.filter(p=>p%3n===0n).length===1&&allnodes.filter(p=>p%3n===2n).length===1,"three supply");let R=roots.reduce((a,b)=>a*b,1n);check(R>(1n<<BigInt(n-1))&&R<(1n<<BigInt(n)),"mass");check(roots.every(p=>p<(1n<<BigInt(n/2))),"proper factor size")}
  profiles.push({k,X,Y,rows})
 }
 let capacityChecks=0;for(let m=70;m<=250;m+=5)for(let c=1;c<=3;c++)for(let M=m;M<=m+50;M+=10){if(m*m<=42*c*M+4*m)continue;let n=m*M;for(let q=Math.floor(n/(2*M))+1;q*m<c*n;q+=Math.max(1,Math.floor(m/7))){let left=(BigInt(q*M)+2n*BigInt(n))*(4n*BigInt(c*n)+BigInt(q*m));let right=(21n*BigInt(c*M)+2n*BigInt(m))*BigInt(n*q);check(left<right,"cross multiplied capacity");capacityChecks++}}
 return {baseInterval:[46,141],profiles,qChecks,thresholdTrees,labelChecks,capacityChecks}
};
console.log(JSON.stringify(audit(), null, 2));
