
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
 E.forEach(([i,j],z)=>{rowE[i].push(z);colE[j].push(z);idx.set(i*b+j,z)});for(let i=0;i<a;i++)if(rowE[i].length!==(i<l?P-1:P))throw Error("row degree");for(let j=0;j<b;j++)if(colE[j].length!==(j<m?Q-1:Q))throw Error("col degree");
 for(let id=0;id<E.length;id++){let [i,j]=E[id],cols=O[id].T.slice(),rr=[],cc=[];if(i<l&&j<m)throw Error("LL owner");for(let z of rowE[i])if(z!==id){rr.push([z,cols.length]);cols.push(O[z].w)}for(let z of colE[j])if(z!==id){cc.push([z,cols.length]);cols.push(O[z].w)}
 let Z=echelon(trans(cols,M),cols.length),exp=C-Number(i<l)-Number(j<m);if(Z.rank!==M||Z.ker.length!==exp)return{bad:"local source",id,rank:Z.rank,exp,ker:Z.ker.length};src.push({i,j,id,rr,cc,K:Z.ker,off:n});n+=exp;}
 function put(e,axis,target,f,row){let vars=axis===0?alpha:beta,list=axis===0?e.rr:e.cc;for(let z=0;z<e.K.length;z++){let s=0;for(let [id,j]of list)s+=mod(vars[id][target]-vars[e.id][target])*e.K[z][j]%p*dot(f,O[id].w);row[e.off+z]=mod(s)}}
 let HH=[],LL=[];for(let i=0;i<a;i++)for(let j=0;j<b;j++)if((i<l||j<m)&&!idx.has(i*b+j)){let F=echelon([...rowE[i],...colE[j]].map(z=>O[z].w),M);if(F.ker.length!==Number(i<l)+Number(j<m))return{bad:"target",i,j,rank:F.rank};for(let f of F.ker){let row=new Int32Array(n);if(i<l)for(let id of colE[j])put(src[id],0,i,f,row);if(j<m)for(let id of rowE[i])put(src[id],1,j,f,row);(i<l&&j<m?LL:HH).push(row)}}
 let Z=echelon(HH,n),L=LL.map(row=>Int32Array.from(Z.ker.map(v=>dot(row,v)))),T=echelon(L,Z.ker.length,false),rank=Z.rank+T.rank,R=HH.length+LL.length,expected=sign==="upper"?R:n;
 return{ok:rank===expected,sign,source:n,target:R,rank,expected,high:{rows:HH.length,rank:Z.rank,ker:Z.ker.length,det:Z.det},LL:{rows:LL.length,cols:Z.ker.length,rank:T.rank,det:T.det}}
}

function decodeAffine(meta,s){
 let b=s.slice(meta.offset,meta.offset+meta.length);if(b.length!==meta.length||!/^[0-9a-z]+$/.test(b))throw Error("literal raw");
 let k=0,read=()=>{let x=parseInt(b.slice(k,k+2),36);k+=2;if(!Number.isInteger(x)||x<0||k>b.length)throw Error("read");return x};
 let {dims,P,Q,l,m,a,b:cols,records,Z}=meta,E=[],owners=[],alpha=[],beta=[],loR=Array.from({length:l},(_,i)=>i),loC=Array.from({length:m},(_,i)=>i);
 let C=dims.reduce((s,x)=>s+x-1,0)-1,M=dims.reduce((s,x)=>s*x,1);
 if(![[2,6],[3,4]].some(d=>JSON.stringify(d)===JSON.stringify(dims))||P!==2||Q!==10||M!==12||l!==5||m!==2*C-1||Z!==C+1||records!==2*a-l||records!==Q*cols-m||meta.rw!==2+Z+l+m||((cols-m-2*Math.floor(l/2))&1)!==meta.parity)throw Error("meta");
 let seen=new Set;
 for(let h=0;h<records;h++){let i=read(),j=read();if(i>=a||j>=cols||(i<l&&j<m)||seen.has(i*cols+j))throw Error("owner graph");seen.add(i*cols+j);E.push([i,j]);let v=Array.from({length:Z},read),x=Array.from({length:l},read),y=Array.from({length:m},read);if(v.some(z=>z<1||z>=p)||x.some((z,k)=>i===k?z!==0:z<1||z>=p)||y.some((z,k)=>j===k?z!==0:z<1||z>=p))throw Error("coord");owners.push(v);alpha.push(x);beta.push(y)}
 if(k!==b.length)throw Error("record length");
 return {dims,P,Q,l,m,a,b:cols,E,owners,alpha,beta,loR,loC}
}
function replayAffineManifest(meta,s){if(meta.prime!==p||meta.totalLength!==s.length||meta.records.length!==4)throw Error("manifest");let logs=[],seen=new Set;for(let r of meta.records){let key=r.dims.join("x")+r.parity;if(seen.has(key))throw Error("duplicates");seen.add(key);let z=affineReplay(decodeAffine(r,s),"lower");if(!z.ok)throw Error("rank");logs.push({dims:r.dims,par:r.parity,...z})}return logs}
return {decodeAffine,replayAffineManifest,affineReplay};
