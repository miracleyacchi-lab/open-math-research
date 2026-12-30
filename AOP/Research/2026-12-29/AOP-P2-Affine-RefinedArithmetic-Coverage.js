
function ceil(a,b){return Math.floor((a+b-1)/b)}
function allChecks(){let types=[];function rec(ds,prod,last){if(ds.length>=2)types.push({dims:ds,M:prod,C:ds.reduce((s,a)=>s+a-1,0)-1,Q:prod-2});for(let a=last;prod*a<=101;a++)rec([...ds,a],prod*a,a)}rec([],1,2);types=types.filter(x=>x.C>=4&&x.Q<100);let bad=[],total=0;
for(let {dims,C,Q} of types)for(let l=ceil(Q,2);l<=Q;l++){let v=C-1,m=2*v+1,leaf=Math.floor(l/2),perf=2*l===Q,force=perf?ceil(leaf,v):0,Sp=m*(Q-1)-(perf?2*leaf:0)+(l%2),load=leaf+(leaf%2)+(l%2)*(leaf%2?0:2),R=2*l-load,delta=Math.max(0,Q-1-R);for(let parity=0;parity<2;parity++){if((Sp-Q*parity)%2)continue;total++;let k=Math.floor(Sp/Q);if(k%2!==parity)k--;let s=(Sp-k*Q)/2,s1=Math.min(s,Q-1-force),s2=s-s1,forced=force+Number(s1===1||s2===1),den=Q-1-forced,t=ceil(Q-1,k),ell=l%2,proj=Q%2?(Q-3)/2:Q/2,I=ceil(delta*(Q-t-ell),den),Imax=ceil(delta*Q,den);let reasons=[];if(t+ell+I>l)reasons.push("singleton");if(Imax+1>proj)reasons.push("proj");if([s1,s2].some(x=>x>=2&&(ceil(delta*x,den)>Math.floor(x/2)||ceil(delta*x,den)+2>proj)))reasons.push("special");if(2*(Q-1-force-s2)<=Q)reasons.push("long");if(s2>Q-1-force||k<1||den<=0||delta>den)reasons.push("capacity");if(reasons.length)bad.push({dims,C,Q,l,parity,k,s,s1,s2,force,delta,den,t,ell,I,Imax,proj,reasons});}}
return {types:types.length,total,bad}
}
return allChecks;
