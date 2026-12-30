
const p=1009;
function mod(x){let z=x%p;return z<0?z+p:z}
function inv(a){let r=1,e=p-2;while(e){if(e&1)r=r*a%p;a=a*a%p;e>>=1}return r}
function rng(seed){let x=seed>>>0;return ()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return 1+(x>>>0)%(p-1)}}
function dot(a,b){let s=0;for(let i=0;i<a.length;i++)s+=a[i]*b[i];return mod(s)}
function product(v){let z=[1];for(let f of v){let a=[];for(let x of z)for(let y of f)a.push(x*y%p);z=a}return z}
function getMark(dims,flat){let k=0,v=dims.map(d=>[1,...flat.slice(k,k+=d-1)]),w=product(v),T=[w];for(let z=0;z<dims.length;z++)for(let h=1;h<dims[z];h++){let vv=v.slice();vv[z]=Array.from({length:dims[z]},(_,j)=>+(j===h));T.push(product(vv))}return{w,T}}
function echelon(A,n,wantKer=true){let B=A.map(r=>Int32Array.from(r)),m=B.length,piv=[],r=0,det=1,sgn=1,pr=[];let ri=Array.from({length:m},(_,i)=>i);
 for(let j=0;j<n&&r<m;j++){let z=r;while(z<m&&!B[z][j])z++;if(z===m)continue;if(z!==r){[B[z],B[r]]=[B[r],B[z]];[ri[z],ri[r]]=[ri[r],ri[z]];sgn=-sgn}let a=B[r][j],v=B[r],ai=inv(a);det=det*a%p;v[j]=1;for(let k=j+1;k<n;k++)v[k]=v[k]*ai%p;
 for(let i=r+1;i<m;i++){let w=B[i],c=w[j];if(!c)continue;w[j]=0;for(let k=j+1;k<n;k++)if(v[k])w[k]=mod(w[k]-c*v[k])}
 piv.push(j);pr.push(ri[r]);r++}
 let ker=[];if(wantKer){let ps=new Set(piv);for(let free=0;free<n;free++)if(!ps.has(free)){let v=new Int32Array(n);v[free]=1;for(let i=r-1;i>=0;i--){let j=piv[i],s=0,w=B[i];for(let k=j+1;k<n;k++)if(v[k]&&w[k])s+=v[k]*w[k];v[j]=mod(-s)}ker.push(v)}}
 return{rank:r,ker,piv,pr,det:mod(det*sgn),sqdet:r===m&&m===n?mod(det*sgn):null}}
function trans(C,M){return Array.from({length:M},(_,i)=>C.map(c=>c[i]))}
function replay(raw,sign,keepPiv=false){let {dims,P,Q,L,kind,a,b,nc,E,comp,loR,loC,owners,alpha,beta,external}=raw,M=P+Q,C=dims.reduce((a,b)=>a+b-1,0)-1;
 let O=owners.map(v=>getMark(dims,v)),rowE=Array.from({length:a},()=>[]),colE=Array.from({length:b},()=>[]),idx=new Map(),rmap=new Map(loR.map((v,i)=>[v,i])),cmap=new Map(loC.map((v,i)=>[v,i]));
 E.forEach(([i,j],z)=>{rowE[i].push(z);colE[j].push(z);idx.set(i*b+j,z)});
 let extR=external?external.rows.map(rs=>rs.map(v=>getMark(dims,v).w)):null,extC=external?external.cols.map(rs=>rs.map(v=>getMark(dims,v).w)):null;
 let sn=Array(nc).fill(0),src=[],slog=[];
 for(let id=0;id<E.length;id++){let [i,j]=E[id],cols=O[id].T.slice(),rr=[],cc=[],co=comp[id];for(let z of rowE[i])if(z!==id){rr.push([z,cols.length]);cols.push(O[z].w)}for(let z of colE[j])if(z!==id){cc.push([z,cols.length]);cols.push(O[z].w)}
 let Z=echelon(trans(cols,M),cols.length);let exp=C-Number(rmap.has(i))-Number(cmap.has(j));if(Z.rank!==M||Z.ker.length!==exp)return{bad:"local-source",id,exp,rank:Z.rank,ker:Z.ker.length};src.push({i,j,id,rr,cc,K:Z.ker,off:sn[co],co});sn[co]+=Z.ker.length;if(keepPiv)slog.push([Z.piv,Z.pr]);}
 function put(e,axis,target,f,row){let vars=axis===0?alpha:beta,list=axis===0?e.rr:e.cc;for(let z=0;z<e.K.length;z++){let s=0;for(let [id,j]of list)s+=mod(vars[id][target]-vars[e.id][target])*e.K[z][j]%p*dot(f,O[id].w);row[e.off+z]=mod(s)}}
 let HH=Array.from({length:nc},()=>[]),tarlog=[];
 for(let j=0;j<b;j++)if(!cmap.has(j)){let co=src[colE[j][0]].co;for(let r=0;r<L;r++){let i=loR[r];if(idx.has(i*b+j))continue;let z=[...colE[j].map(id=>O[id].w),...(extR?extR[r]:rowE[i].map(id=>O[id].w))],F=echelon(z,M);if(F.ker.length!==1)return{bad:"Rtarget",i,j,rank:F.rank};let row=new Int32Array(sn[co]);for(let id of colE[j])put(src[id],0,r,F.ker[0],row);HH[co].push(row);if(keepPiv)tarlog.push([i,j,F.piv,F.pr]);}}
 for(let i=0;i<a;i++)if(!rmap.has(i)){let co=src[rowE[i][0]].co;for(let s=0;s<L;s++){let j=loC[s];if(idx.has(i*b+j))continue;let z=[...rowE[i].map(id=>O[id].w),...(extC?extC[s]:colE[j].map(id=>O[id].w))],F=echelon(z,M);if(F.ker.length!==1)return{bad:"Ctarget",i,j,rank:F.rank};let row=new Int32Array(sn[co]);for(let id of rowE[i])put(src[id],1,s,F.ker[0],row);HH[co].push(row);if(keepPiv)tarlog.push([i,j,F.piv,F.pr]);}}
 let ker=[],high=[],totH=0,totRows=0,off=[],n=0;for(let co=0;co<nc;co++){let Z=echelon(HH[co],sn[co]);high.push({source:sn[co],target:HH[co].length,rank:Z.rank,ker:Z.ker.length,det:Z.det,...(keepPiv?{piv:Z.piv,pr:Z.pr}:{})});ker.push(Z.ker);totH+=Z.rank;totRows+=HH[co].length;off.push(n);n+=Z.ker.length;}
 let LL=[];if(kind==="holes"||kind==="migrated"){function project(row,co,out){for(let j=0;j<ker[co].length;j++){let s=0,v=ker[co][j];for(let k=0;k<row.length;k++)if(row[k])s+=row[k]*v[k];out[off[co]+j]=mod(s+out[off[co]+j])}}
 for(let r=0;r<L;r++)for(let s=0;s<L;s++){let i=loR[r],j=loC[s],F=echelon([...rowE[i],...colE[j]].map(z=>O[z].w),M);if(F.ker.length!==2)return{bad:"LLtarget",i,j,rank:F.rank};if(keepPiv)tarlog.push([i,j,F.piv,F.pr]);for(let f of F.ker){let row=new Int32Array(sn[r]),col=new Int32Array(sn[s]),out=new Int32Array(n);for(let id of rowE[i])put(src[id],1,s,f,row);for(let id of colE[j])put(src[id],0,r,f,col);project(row,r,out);project(col,s,out);LL.push(out)}}}
 let Z=echelon(LL,n,false),S=sn.reduce((a,b)=>a+b,0),R=totRows+LL.length,rank=totH+Z.rank,exp=sign==="upper"?R:S;
 return{ok:rank===exp,sign,source:S,target:R,rank,expected:exp,high,LL:{rows:LL.length,cols:n,rank:Z.rank,det:Z.det,...(keepPiv?{piv:Z.piv,pr:Z.pr}:{})},...(keepPiv?{sourcePiv:slog,targetPiv:tarlog}:{})}
}

function gcd(a,b){return b?gcd(b,a%b):a}
function decodeLiteral(meta,chunks){
 const M=meta.dims.reduce((a,b)=>a*b,1),C=meta.dims.reduce((a,b)=>a+b-1,0)-1;
 if(![[2,3],[2,2,2],[2,4],[3,3],[2,2,3],[2,2,2,2]].some(ds=>JSON.stringify(ds)===JSON.stringify(meta.dims)))throw Error("core type");
 if(meta.P+meta.Q!==M||meta.P<2||meta.P>meta.Q||meta.g!==gcd(meta.P,meta.Q))throw Error("degrees");
 const mu=Math.ceil(C*meta.P*meta.Q/M),L=meta.sign==="upper"?mu-1:mu;
 if(!["upper","lower"].includes(meta.sign)||L!==meta.L)throw Error("literal sign");
 const body=chunks[meta.chunk].slice(meta.offset,meta.offset+meta.length);
 if(body.length!==meta.length||body.length%2||!/^[0-9a-z]+$/.test(body))throw Error("raw length");
 let ix=0;function read(){let n=parseInt(body.slice(ix,ix+2),36);ix+=2; if(!Number.isInteger(n)||n<0||ix>body.length)throw Error("literal");return n}
 let raw={dims:meta.dims,P:meta.P,Q:meta.Q,L,kind:meta.kind,g:meta.g,a:meta.a,b:meta.b,nc:meta.nc,loR:meta.loR,loC:meta.loC,E:[],comp:[],owners:[],alpha:[],beta:[],external:null};
 const Z=C+1;if(Z!==meta.Z||meta.rw!==3+Z+2*L)throw Error("record shape");
 function mark(){let f=Array.from({length:Z},read);if(f.some(x=>x<1||x>=p))throw Error("mark scalar");return f}
 for(let k=0;k<meta.records;k++){raw.comp.push(read());let i=read(),j=read();raw.E.push([i,j]);raw.owners.push(mark());let a=Array.from({length:L},read),b=Array.from({length:L},read);
 if(a.some((x,r)=>(i===raw.loR[r]?x!==0:x<1||x>=p))||b.some((x,s)=>(j===raw.loC[s]?x!==0:x<1||x>=p)))throw Error("velocity scalar");
 raw.alpha.push(a);raw.beta.push(b)}
 if(meta.external)raw.external={rows:Array.from({length:L},()=>Array.from({length:meta.P-1},mark)),cols:Array.from({length:L},()=>Array.from({length:meta.Q-1},mark))};
 if(ix!==body.length)throw Error("trailing data");
 verifyGraph(raw);
 return raw
}
function verifyGraph(raw){
 let {P,Q,L,kind,g,E,comp,loR,loC,a,b,nc,external}=raw,exp=[],co=[],rr=[],ss=[],aa,bb,cc;
 if(kind==="holes"){aa=L*Q;bb=L*P;cc=L; if(external)throw Error("unexpected pools");for(let c=0;c<L;c++){rr.push(c*Q);ss.push(c*P);for(let i=0;i<Q;i++)for(let j=0;j<P;j++)if(i||j){exp.push([c*Q+i,c*P+j]);co.push(c)}}}
 else if(kind==="complete"||kind==="frac"){if(!external)throw Error("pool absent");let q=Q/g,pp=P/g,h=g+1,A=kind==="complete"?Q:h*q,B=kind==="complete"?P:h*pp;if(kind==="frac"&&g<2)throw Error("fraction multiplier");aa=A+L;bb=B+L;cc=1;for(let i=0;i<A;i++)for(let j=0;j<B;j++)if(kind==="complete"||Math.floor(i/q)!==Math.floor(j/pp)){exp.push([i,j]);co.push(0)}for(let r=0;r<L;r++){rr.push(A+r);ss.push(B+r)}}
 else throw Error("unapproved graph");
 if(a!==aa||b!==bb||nc!==cc||JSON.stringify(E)!==JSON.stringify(exp)||JSON.stringify(comp)!==JSON.stringify(co)||JSON.stringify(loR)!==JSON.stringify(rr)||JSON.stringify(loC)!==JSON.stringify(ss))throw Error("literal graph mismatch")
}
function verifyCoverage(manifest){
 const types=[[2,3],[2,2,2],[2,4],[3,3],[2,2,3],[2,2,2,2]],ids=new Set(),expected=new Set();
 for(let dims of types){let M=dims.reduce((a,b)=>a*b,1);for(let P=2;P<=M/2;P++){let Q=M-P,g=gcd(P,Q);for(let sign of ["upper","lower"])for(let kind of ["holes","complete",...(g>1?["frac"]:[])]){let id=dims.join("x")+"-"+P+"-"+Q+"-"+sign+"-"+kind;if(id!=="2x4-2-6-upper-holes")expected.add(id)}}}
 for(let r of manifest.records){let id=r.dims.join("x")+"-"+r.P+"-"+r.Q+"-"+r.sign+"-"+r.kind;if(id!==r.id||ids.has(id)||!expected.has(id))throw Error("dispatch");ids.add(id)}
 if(ids.size!==expected.size||ids.size!==121)throw Error("coverage");
}
function replayManifest(manifest,chunks,keepPiv=false){
 if(manifest.prime!==p||chunks.length!==manifest.chunks.length)throw Error("manifest shape");
 chunks.forEach((s,i)=>{if(typeof s!=="string"||s.length!==manifest.chunks[i].length)throw Error("chunk size")});
 verifyCoverage(manifest);let logs=[];
 // No random generation is used. Every record is literal.
 for(let meta of manifest.records){let raw=decodeLiteral(meta,chunks);let z=replay(raw,meta.sign,keepPiv);if(!z.ok)throw Error(meta.id+" "+JSON.stringify(z));logs.push({id:meta.id,...z})}
 return logs;
}
return {decodeLiteral,replayManifest,replay,verifyCoverage};
