
function make7(dims,n,seed){
 let state=seed>>>0;function rng(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0}
 let codes=Array.from({length:512},(_,i)=>i);for(let i=511;i>0;i--){let j=rng()%(i+1),t=codes[i];codes[i]=codes[j];codes[j]=t}
 let inv=[0,1,4,5,2,3,6],factors=[];
 for(let i=0;i<n;i++){let code=codes[i],tuple=[];for(let k=0;k<3;k++){let z=code&7;code>>>=3;tuple.push(z===7?[0,1]:[1,z])}
  for(let d of dims.slice(3)){let a;do{a=Array.from({length:d},()=>rng()%7)}while(!a.some(x=>x));let q=inv[a.find(x=>x)];tuple.push(a.map(x=>x*q%7))}factors.push(tuple)}
 return {schema:"actual-pure-tangent-v1",field:7,dims,n,seed,factors,columnOrder:"point order; radial then axis 0..4 and basis coord ascending except first nonzero pivot",rowOrder:"lexicographic physical tensor indices, last axis fastest",normalization:"all physical factors first nonzero=1; distinct normalized W triples"}
}
function mat7(raw){
 let {dims,n,factors}=raw,N=dims.reduce((a,b)=>a*b,1),NC=n*(1+dims.reduce((s,d)=>s+d-1,0)),W=Math.ceil(NC/32),R0=new Uint32Array(N*W),R1=new Uint32Array(N*W),R2=new Uint32Array(N*W),col=0,nnz=0;
 let strides=dims.map((_,i)=>dims.slice(i+1).reduce((a,b)=>a*b,1));
 for(let fs of factors){
  let supp=fs.map(a=>a.flatMap((x,j)=>x?[[j,x]]:[])),first=supp.map(x=>x[0][0]);
  function add(s){function rec(i,idx,v){if(i===s.length){let off=idx*W+(col>>>5),mask=1<<(col&31);if(v&1)R0[off]|=mask;if(v&2)R1[off]|=mask;if(v&4)R2[off]|=mask;nnz++;return}for(let [j,a] of s[i])rec(i+1,idx+j*strides[i],v*a%7)}rec(0,0,1);col++}
  add(supp);
  for(let i=0;i<dims.length;i++)for(let j=0;j<dims[i];j++)if(j!==first[i]){let s=supp.slice();s[i]=[[j,1]];add(s)}
 }
 if(col!==NC)throw Error("column count "+col+" != "+NC);
 return {R0,R1,R2,N,NC,W,nnz}
}
function rank7(R0,R1,R2,N,W,NC=N,k=3,progress=()=>{}){
 let rowid=Int32Array.from({length:N},(_,i)=>i),p=0,c=0,rowtrace=[],coltrace=[],pivtrace=[],det=1;
 const inv=[0,1,4,5,2,3,6];
 function val(r,j){let off=r*W+(j>>>5),s=j&31;return ((R0[off]>>>s)&1)|(((R1[off]>>>s)&1)<<1)|(((R2[off]>>>s)&1)<<2)}
 // mul by 2 rotates three bitplanes modulo 7; by 4 rotates twice; negative is complement masked by nonzero.
 function scale(r,f,start){
  if(f===1)return;let rot=f===2||f===5?1:f===4||f===3?2:0,neg=f>=3&&f!==4;
  let off=r*W;
  for(let z=start;z<W;z++){let i=off+z,x=R0[i],y=R1[i],w=R2[i],a,b,d;
   if(rot===1){a=w;b=x;d=y}else if(rot===2){a=y;b=w;d=x}else{a=x;b=y;d=w}
   if(neg){let m=a|b|d;a=(~a)&m;b=(~b)&m;d=(~d)&m}
   R0[i]=a;R1[i]=b;R2[i]=d;
  }
 }
 // End-around carry addition, then canonicalize the 111 representation of zero.
 function addScaled(dstrow,srcrow,f,start){
  if(!f)return;let rot=f===2||f===5?1:f===4||f===3?2:0,neg=f>=3&&f!==4;
  let so=srcrow*W,doff=dstrow*W;
  for(let z=start;z<W;z++){let i=so+z,j=doff+z,x=R0[i],y=R1[i],w=R2[i],a,b,d;
   if(rot===1){a=w;b=x;d=y}else if(rot===2){a=y;b=w;d=x}else{a=x;b=y;d=w}
   if(neg){let m=a|b|d;a=(~a)&m;b=(~b)&m;d=(~d)&m}
   let x0=R0[j],x1=R1[j],x2=R2[j];
   let s0=x0^a,c0=x0&a,e=x1^b,s1=e^c0,c1=(x1&b)|(e&c0),g=x2^d,s2=g^c1,c2=(x2&d)|(g&c1);
   let t0=s0^c2,d0=s0&c2,t1=s1^d0,d1=s1&d0,t2=s2^d1,m=t0&t1&t2;
   R0[j]=t0&~m;R1[j]=t1&~m;R2[j]=t2&~m;
  }
 }
 while(c<NC&&p<N){
  let pcs=[],startc=c,start=startc>>>5;
  for(;c<NC&&pcs.length<k;c++){
   let m=pcs.length,found=-1;
   let pc=Array.from({length:m},(_,i)=>val(p+i,c));
   let pm=Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>val(p+i,pcs[j])));
   for(let r=p+m;r<N;r++){
    let x=val(r,c),av=Array.from({length:m},(_,i)=>val(r,pcs[i]));
    for(let i=0;i<m;i++){let v=av[i];if(!v)continue;x=(x-v*pc[i]+49)%7;for(let j=i+1;j<m;j++)av[j]=(av[j]-v*pm[i][j]+49)%7}
    if(x){found=r;break}
   }
   if(found<0)continue;
   let r0=p+m;rowtrace.push(rowid[found]);coltrace.push(c);
   if(found!==r0){det=(7-det)%7;let id=rowid[found];rowid[found]=rowid[r0];rowid[r0]=id;for(let z=start;z<W;z++){let i=found*W+z,j=r0*W+z,t=R0[i];R0[i]=R0[j];R0[j]=t;t=R1[i];R1[i]=R1[j];R1[j]=t;t=R2[i];R2[i]=R2[j];R2[j]=t}}
   for(let i=0;i<m;i++){let v=val(r0,pcs[i]);if(v)addScaled(r0,p+i,7-v,start)}
   let v=val(r0,c);if(!v)throw Error("pivot prediction failed");
   pivtrace.push(v);det=det*v%7;scale(r0,inv[v],start);pcs.push(c);
  }
  let m=pcs.length;if(!m)break;
  for(let i=m-1;i>=0;i--)for(let j=i+1;j<m;j++){let v=val(p+i,pcs[j]);if(v)addScaled(p+i,p+j,7-v,start)}
  let tw=W-start,tableCount=7**m,T0=new Uint32Array(tableCount*tw),T1=new Uint32Array(tableCount*tw),T2=new Uint32Array(tableCount*tw);
  let n0=new Uint32Array(tw),n1=new Uint32Array(tw),n2=new Uint32Array(tw);
  let block=1;
  for(let i=0;i<m;i++){
   let po=(p+i)*W+start;
   for(let z=0;z<tw;z++){let a=R0[po+z],b=R1[po+z],d=R2[po+z],v=a|b|d;n0[z]=(~a)&v;n1[z]=(~b)&v;n2[z]=(~d)&v}
   for(let s=1;s<7;s++)for(let base=0;base<block;base++){
    let src=((s-1)*block+base)*tw,dst=(s*block+base)*tw;
    for(let z=0;z<tw;z++){
     let x0=T0[src+z],x1=T1[src+z],x2=T2[src+z],a=n0[z],b=n1[z],d=n2[z];
     let s0=x0^a,c0=x0&a,e=x1^b,s1=e^c0,c1=(x1&b)|(e&c0),g=x2^d,s2=g^c1,c2=(x2&d)|(g&c1);
     let t0=s0^c2,d0=s0&c2,t1=s1^d0,d1=s1&d0,t2=s2^d1,mask=t0&t1&t2;
     T0[dst+z]=t0&~mask;T1[dst+z]=t1&~mask;T2[dst+z]=t2&~mask;
    }
   }
   block*=7;
  }
  for(let r=p+m;r<N;r++){
   let idx=0,pow=1;for(let i=0;i<m;i++){idx+=pow*val(r,pcs[i]);pow*=7}if(!idx)continue;let src=idx*tw,dst=r*W+start;
   for(let z=0;z<tw;z++){
    let j=dst+z,x0=R0[j],x1=R1[j],x2=R2[j],a=T0[src+z],b=T1[src+z],d=T2[src+z];
    let s0=x0^a,c0=x0&a,e=x1^b,s1=e^c0,c1=(x1&b)|(e&c0),g=x2^d,s2=g^c1,c2=(x2&d)|(g&c1);
    let t0=s0^c2,d0=s0&c2,t1=s1^d0,d1=s1&d0,t2=s2^d1,mask=t0&t1&t2;
    R0[j]=t0&~mask;R1[j]=t1&~mask;R2[j]=t2&~mask;
   }
  }
  p+=m;if(p%300===0)progress(p,N);
 }
 return {rank:p,det:p===N?det:0,rowTrace:rowtrace.join(","),colTrace:NC===N&&coltrace.length===N?null:coltrace.join(","),pivotTrace:pivtrace.join("")}
}
