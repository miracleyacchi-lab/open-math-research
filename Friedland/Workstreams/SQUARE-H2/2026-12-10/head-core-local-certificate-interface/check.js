const fs=require('node:fs');
function verify(C){
 const {a,m,h,q,k,r,p,marks,blocks}=C;
 const ok=(v,msg)=>{if(!v)throw Error(msg)};
 ok(m===h+2*q&&r===a*q+k&&r===Math.ceil(a*m*m/(a+2*m-2))&&p===1009,"dimensions");
 const mod=x=>((x%p)+p)%p;
 const inv=x=>{let u=1;for(let n=p-2;n;n>>=1,x=x*x%p)if(n&1)u=u*x%p;return u};
 const rr=(A,n)=>{let d=0;const piv=[];for(let j=0;j<n;j++){let s=d;while(s<A.length&&!A[s][j])s++;if(s===A.length)continue;[A[d],A[s]]=[A[s],A[d]];let row=A[d],z=inv(row[j]);for(let l=j;l<row.length;l++)row[l]=mod(row[l]*z);for(let t=d+1;t<A.length;t++){let R=A[t],c=R[j];if(c)for(let l=j;l<row.length;l++)R[l]=mod(R[l]-c*row[l]);}piv.push(j);d++;if(d===A.length)break;}return {rank:d,piv};};
 const coords=(w)=>Array.from({length:a*w*w},(_,i)=>[Math.floor(i/(w*w)),Math.floor(i/w)%w,i%w]);
 const derivatives=(pt,cc,ys,zs,first)=>{const [x,y,z]=pt;let rows=[];if(first)for(let i=0;i<a;i++)rows.push(Int32Array.from(cc,([u,j,l])=>u===i?mod(y[j]*z[l]):0));for(const j of ys)rows.push(Int32Array.from(cc,([i,u,l])=>u===j?mod(x[i]*z[l]):0));for(const l of zs)rows.push(Int32Array.from(cc,([i,j,u])=>u===l?mod(x[i]*y[j]):0));return rows;};
 const range=n=>Array.from({length:n},(_,i)=>i);
 const core=marks.flatMap(pt=>derivatives(pt,coords(h),range(h),range(h),true));
 const cr=rr(core.map(x=>x.slice()),a*h*h).rank;
 ok(cr===C.core_rank,"core rank");
 const lc=coords(h+2),bc=lc.filter(([i,j,l])=>j<2||l<2),cc=lc.filter(([i,j,l])=>j>=2&&l>=2),all=bc.concat(cc);
 const local=blocks.map(B=>range(a).map(i=>[B.first_basis.map(row=>row[i]),[1,B.t[i],...B.y_tails[i]],[1,B.s[i],...B.z_tails[i]]]));
 const markLocal=marks.map(([x,y,z])=>[x,[0,0,...y],[0,0,...z]]);
 const stack=core.map(x=>x.slice()),trace=[],border=[];
 for(const pts of local){
   const E=pts.flatMap(pt=>derivatives(pt,all,range(h+2),range(h+2),true)).concat(markLocal.flatMap(pt=>derivatives(pt,all,[0,1],[0,1],false)));
   const rank=rr(E,bc.length).rank;ok(rank===bc.length,"border rank");
   const tail=E.slice(rank).map(row=>row.slice(bc.length));ok(E.slice(rank).every(row=>row.slice(0,bc.length).every(x=>x===0)),"border clearing");
   stack.push(...tail);const rankStack=rr(stack.map(row=>row.slice()),a*h*h).rank;trace.push(rankStack-cr);border.push(rank);
 }
 ok(trace.every((v,i)=>v===C.rank_trace[i])&&trace.at(-1)===a*h*h-cr,"stack rank");
 const cross=[];const crossCoords=coords(2);
 for(let b=0;b<q;b++)for(let c=0;c<q;c++)if(b!==c){
  const E=[];
  // The two long arms on the actual cross sector b (Y), c (Z).
  for(const [x,y] of local[b])for(let z=0;z<2;z++)E.push(Int32Array.from(crossCoords,([i,j,l])=>l===z?mod(x[i]*y[j]):0));
  for(const [x,,z] of local[c])for(let y=0;y<2;y++)E.push(Int32Array.from(crossCoords,([i,j,l])=>j===y?mod(x[i]*z[l]):0));
  const rank=rr(E,4*a).rank;ok(rank===4*a,`cross ${b},${c}`);cross.push({b,c,rank});
 }
 const allFactors=local.flatMap((pts,b)=>pts.map(([x,y,z])=>{const Y=Array(m).fill(0),Z=Array(m).fill(0);Y[2*b]=y[0];Y[2*b+1]=y[1];Z[2*b]=z[0];Z[2*b+1]=z[1];for(let i=0;i<h;i++){Y[2*q+i]=y[i+2];Z[2*q+i]=z[i+2];}return [x,Y,Z]})).concat(marks.map(([x,y,z])=>[x,[...Array(2*q).fill(0),...y],[...Array(2*q).fill(0),...z]]));
 ok(allFactors.length===r&&allFactors.flat(2).every(v=>v>=0&&v<2*a*m*m+1),"factor bounds");
 return {a,m,r,p,q,h,k,core_matrix:[core.length,a*h*h],core_rank:cr,border_ranks:border,compatibility_trace:trace,final_core_stack_rank:cr+trace.at(-1),cross_sectors:cross,global_coordinate_count:a*m*m,local_coordinate_count:a*h*h+q*bc.length,cross_coordinate_count:q*(q-1)*4*a};
}
console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
