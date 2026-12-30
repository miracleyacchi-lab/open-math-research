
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
function affineReplay(raw,sign){let{dims,P,Q,l,m,a,b,E,owners,alpha,beta,loR,loC}=raw;let M=P+Q,C=dims.reduce((s,d)=>s+d-1,0)-1,O=owners.map(v=>getMark(dims,v)),rowE=Array.from({length:a},()=>[]),colE=Array.from({length:b},()=>[]),idx=new Map(),src=[],n=0;
 E.forEach(([i,j],z)=>{rowE[i].push(z);colE[j].push(z);idx.set(i*b+j,z)});let comp=raw.kind==="complete";for(let i=0;i<a;i++)if(rowE[i].length!==(!comp&&i<l?P-1:P))throw Error("row degree");for(let j=0;j<b;j++)if(colE[j].length!==(!comp&&j<m?Q-1:Q))throw Error("col degree");
 for(let id=0;id<E.length;id++){let [i,j]=E[id],cols=O[id].T.slice(),rr=[],cc=[];if(!comp&&i<l&&j<m)throw Error("LL owner");for(let z of rowE[i])if(z!==id){rr.push([z,cols.length]);cols.push(O[z].w)}for(let z of colE[j])if(z!==id){cc.push([z,cols.length]);cols.push(O[z].w)}
 let Z=echelon(trans(cols,M),cols.length),exp=C-Number(!comp&&i<l)-Number(!comp&&j<m);if(Z.rank!==M||Z.ker.length!==exp)return{bad:"local source",id,rank:Z.rank,exp,ker:Z.ker.length};src.push({i,j,id,rr,cc,K:Z.ker,off:n});n+=exp;}
 function put(e,axis,target,f,row){let vars=axis===0?alpha:beta,list=axis===0?e.rr:e.cc;for(let z=0;z<e.K.length;z++){let s=0;for(let [id,j]of list)s+=mod(vars[id][target]-vars[e.id][target])*e.K[z][j]%p*dot(f,O[id].w);row[e.off+z]=mod(s)}}
 let HH=[],LL=[];if(!comp){for(let i=0;i<a;i++)for(let j=0;j<b;j++)if((i<l||j<m)&&!idx.has(i*b+j)){let F=echelon([...rowE[i],...colE[j]].map(z=>O[z].w),M);if(F.ker.length!==Number(i<l)+Number(j<m))return{bad:"target",i,j,rank:F.rank};for(let f of F.ker){let row=new Int32Array(n);if(i<l)for(let id of colE[j])put(src[id],0,i,f,row);if(j<m)for(let id of rowE[i])put(src[id],1,j,f,row);(i<l&&j<m?LL:HH).push(row)}}}
else{let extR=raw.external.rows.map(x=>x.map(v=>getMark(dims,v).w)),extC=raw.external.cols.map(x=>x.map(v=>getMark(dims,v).w));for(let j=0;j<b;j++)for(let r=0;r<l;r++){let F=echelon([...colE[j].map(id=>O[id].w),...extR[r]],M);if(F.ker.length!==1)return{bad:"Rtarget",j,r};let row=new Int32Array(n);for(let id of colE[j])put(src[id],0,r,F.ker[0],row);HH.push(row)}for(let i=0;i<a;i++)for(let s=0;s<m;s++){let F=echelon([...rowE[i].map(id=>O[id].w),...extC[s]],M);if(F.ker.length!==1)return{bad:"Ctarget",i,s};let row=new Int32Array(n);for(let id of rowE[i])put(src[id],1,s,F.ker[0],row);HH.push(row)}}
 let Z=echelon(HH,n),L=LL.map(row=>Int32Array.from(Z.ker.map(v=>dot(row,v)))),T=echelon(L,Z.ker.length,false),rank=Z.rank+T.rank,R=HH.length+LL.length,expected=sign==="upper"?R:n;
 return{ok:rank===expected,sign,source:n,target:R,rank,expected,high:{rows:HH.length,rank:Z.rank,ker:Z.ker.length,det:Z.det},LL:{rows:LL.length,cols:Z.ker.length,rank:T.rank,det:T.det}}
}

function expectedIds(){let types=[[2,3],[2,2,2],[2,4],[3,3],[2,2,3],[2,2,2,2]],ids=new Set;for(let ds of types){let C=ds.reduce((s,x)=>s+x-1,0)-1,Q=ds.reduce((a,b)=>a*b,1)-2;for(let [m,sign,lo,hi] of [[2*C-1,"upper",1,Math.floor((Q-1)/2)],[2*C-1,"lower",Math.ceil(Q/2),Q],[2*C,"lower",1,Math.floor((Q+1)/2)]])for(let l=lo;l<=hi;l++)for(let par=0;par<2;par++)if((Q*par-m+l)%2===0){let pre=ds.join("x")+"-"+l+"-"+m+"-"+sign;ids.add(pre+"-"+par);ids.add(pre+"-complete")}}
return ids}
function decodeSmallAffine(meta,chunks){
 let body=chunks[meta.chunk].slice(meta.offset,meta.offset+meta.length),ix=0;if(body.length!==meta.length||!/^[0-9a-z]+$/.test(body))throw Error("raw body");function read(){let x=parseInt(body.slice(ix,ix+2),36);ix+=2;if(ix>body.length||!Number.isInteger(x)||x<0)throw Error("read");return x}
 let {dims,P,Q,l,m,sign,kind,a,b,records,Z}=meta,M=dims.reduce((x,y)=>x*y,1),C=dims.reduce((x,y)=>x+y-1,0)-1,comp=kind==="complete";
 if(P!==2||M!==Q+2||Z!==C+1||meta.rw!==2+Z+l+m||!expectedIds().has(meta.id)||C<2||C>3||!["affine","complete"].includes(kind)||meta.external!==comp)throw Error("metadata");
 if(comp){if(a!==Q||b!==2||records!==2*Q||meta.parity!==null)throw Error("packet")}
 else {if(2*a-l!==Q*b-m||records!==2*a-l||b%2!==meta.parity||a<l||b<m)throw Error("affine counts")}
 let loR=Array.from({length:l},(_,i)=>comp?a+i:i),loC=Array.from({length:m},(_,i)=>comp?b+i:i),E=[],owners=[],alpha=[],beta=[],seen=new Set;
 function mark(){let v=Array.from({length:Z},read);if(v.some(x=>x<1||x>=p))throw Error("mark");return v}
 for(let k=0;k<records;k++){let i=read(),j=read();if(i>=a||j>=b||(!comp&&i<l&&j<m)||seen.has(i*b+j))throw Error("graph");seen.add(i*b+j);E.push([i,j]);owners.push(mark());let x=Array.from({length:l},read),y=Array.from({length:m},read);if(x.some((v,k)=>i===loR[k]?v!==0:v<1||v>=p)||y.some((v,k)=>j===loC[k]?v!==0:v<1||v>=p))throw Error("velocity");alpha.push(x);beta.push(y)}
 let external=null;if(comp)external={rows:Array.from({length:l},()=>[mark()]),cols:Array.from({length:m},()=>Array.from({length:Q-1},mark))};if(ix!==body.length)throw Error("trailing");
 let D=2*C*Q-2*l-Q*m,r=records;if(sign==="upper"&&(D<=0||(!comp&&r*D<M*l*m)))throw Error("upper room");if(sign==="lower"&&D>0)throw Error("lower room");
 return{dims,P,Q,l,m,kind,a,b,E,loR,loC,owners,alpha,beta,external}
}
function replaySmallAffineManifest(manifest,chunks){if(manifest.prime!==p||chunks.length!==manifest.chunks.length)throw Error("manifest");chunks.forEach((s,i)=>{if(s.length!==manifest.chunks[i].length)throw Error("chunk")});let ids=expectedIds(),seen=new Set,logs=[];for(let r of manifest.records){let id=r.dims.join("x")+"-"+r.l+"-"+r.m+"-"+r.sign+"-"+(r.kind==="affine"?r.parity:"complete");if(id!==r.id||!ids.has(id)||seen.has(id))throw Error("dispatch");seen.add(id);let z=affineReplay(decodeSmallAffine(r,chunks),r.sign);if(!z.ok)throw Error(id+" "+JSON.stringify(z));logs.push({id,...z})}if(seen.size!==ids.size||seen.size!==106)throw Error("coverage");return logs}
return {replaySmallAffineManifest,decodeSmallAffine,affineReplay,expectedIds};
