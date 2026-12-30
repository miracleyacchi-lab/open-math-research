
function checkPartialRecord(x){
 let {C,M,P,Q,lam,upper,h,z,n,u,v,H,K,N,X,D,kR,kC,records,rowForbidden,colForbidden,rowBaseline,colBaseline,rowFree,colFree}=x;
 const A=P-1,B=Q-1,fail=(s)=>{throw new Error(s)};
 if(P+Q!==M||P<C+1||Q<C+1||C<2||lam!==Math.ceil(C*P*Q/M)-Number(upper))fail("critical");
 if(C*P*Q-(Math.ceil(C*P*Q/M)-1)*M<C)fail("upper D");
 if(h<0||z<0||h>C-1||z+1>C-1||n<1||n>=B||u<0||v<0||u+v!==C-1)fail("groups");
 if(H!==lam-1-h-u*B||K!==lam-1-z-1-v*A||H<0||K<0)fail("remaining groups");
 if(N!==h*A+z*B+n||X!==(lam-1)*(A+B)-C*A*B||D!==C*P*Q-lam*M)fail("signed math");
 if(upper?N<X||N>X+D-C:N>X||N<X+D-C)fail("window");
 let rankT=H*A+K*B+B-n;if(upper?rankT>A*B:rankT<A*B)fail("HH residual sign");
 if(records.length!==lam||kR.length!==A||kC.length!==B||rowBaseline.length!==A||colBaseline.length!==B)fail("sizes");
 const fr=new Set(rowForbidden),fc=new Set(colForbidden),rf=new Set(rowFree),cf=new Set(colFree),rb=new Map(),cb=new Map();
 if(fr.size!==z+1||fc.size!==h||fr.has(0)||fc.has(0)||[...fr].some(k=>fc.has(k)))fail("forbidden");
 for(let j=0;j<A;j++){if(rowBaseline[j].length!==v)fail("row baseline length");for(let s of rowBaseline[j]){if(!Number.isInteger(s)||s<=0||s>=lam||fr.has(s)||rb.has(s))fail("row baseline disjoint");rb.set(s,j)}}
 for(let i=0;i<B;i++){if(colBaseline[i].length!==u)fail("col baseline length");for(let s of colBaseline[i]){if(!Number.isInteger(s)||s<=0||s>=lam||fc.has(s)||cb.has(s))fail("col baseline disjoint");cb.set(s,i)}}
 if(rf.size!==K+1||cf.size!==H+1||!rf.has(0)||!cf.has(0))fail("free size");
 for(let k=0;k<lam;k++){if(Number(fr.has(k))+Number(rb.has(k))+Number(rf.has(k))!==1)fail("row axis partition");if(Number(fc.has(k))+Number(cb.has(k))+Number(cf.has(k))!==1)fail("col axis partition")}
 let rr=Array(A).fill(0),cc=Array(B).fill(0),rs=Array(A).fill(0),cs=Array(B).fill(0),total=0;
 for(let off=0;off<lam;off++){
   let {R,C:S}=records[off];if(!Array.isArray(R)||!Array.isArray(S)||R.length+S.length>2||upper&&R.length+S.length!==2)fail("target slots");
   if(R.length&&fr.has(off)||S.length&&fc.has(off))fail("forbidden slot");
   if(rb.has(off)&&R.some(j=>j!==rb.get(off))||cb.has(off)&&S.some(i=>i!==cb.get(off)))fail("private baseline slot");
   let exR=R.length===2&&R[0]===R[1],exC=S.length===2&&S[0]===S[1];
   for(let j of R){if(!Number.isInteger(j)||j<0||j>=A)fail("row source");rr[j]++;if(!exR)rs[j]++}
   for(let i of S){if(!Number.isInteger(i)||i<0||i>=B)fail("col source");cc[i]++;if(!exC)cs[i]++}
   total+=R.length+S.length;
 }
 for(let j=0;j<A;j++)if(rr[j]!==kR[j]||rs[j]>1||kR[j]>C-1-h||(!upper&&kR[j]!==C-1-h))fail("row source capacity");
 for(let i=0;i<B;i++){let cap=C-1-z-Number(i<n);if(cc[i]!==kC[i]||cs[i]>1||kC[i]>cap||(!upper&&kC[i]!==cap))fail("col source capacity")}
 if(upper?total!==2*lam:total>2*lam)fail("LL global sign");
 return {C,M,P,Q,lam,upper,N,X,D,HHSource:A*B,HHTarget:rankT,LLSlots:total,LLTarget:2*lam,freeRow:rf.size,freeCol:cf.size,baselineRow:rb.size,baselineCol:cb.size}
}

// Read literal records, verify each by records.map(checkPartialRecord). No search needed.