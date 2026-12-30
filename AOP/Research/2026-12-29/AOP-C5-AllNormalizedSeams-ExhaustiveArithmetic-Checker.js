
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

function checkChainAllocation(x){
 const {C,M,P,Q,lam,D,hR,hC,nR,nC,uA,vA,HA,KA,uB,vB,HB,LB,ta,tb,sA,sB,kr,kc,records,rowBaseline,colBaseline,rowBridge,colBridge,rowFree,colFree,crossAs,crossBs}=x;
 const A=P-1,B=Q-1,L=Math.ceil(C*P*Q/M),fail=s=>{throw new Error(s)};
 if(P+Q!==M||P<C+1||Q<C+1||lam!==L-1||D!==C*P*Q-lam*M||D<=0||D>=C||2*D<C)fail("critical");
 for(let [h,n,dim] of [[hR,nR,A],[hC,nC,B]])if(h<0||n<0||n>=dim||h+Number(n>0)>C-1)fail("mixed counts");
 if(sA!==hC+1||sB!==hR+1||sA+sB>C)fail("special rank");
 if(uA+vA!==C-1||uB+vB!==C-1||Math.min(uA,vA,uB,vB)<0)fail("baseline");
 if(HA!==lam-uA*Q||KA!==lam-1-hC-Number(nC>0)-vA*A||HB!==lam-1-hR-Number(nR>0)-uB*B||LB!==lam-vB*P||Math.min(HA,KA,HB,LB)<0)fail("groups");
 if(KA+Number(nC>0)>A||HB+Number(nR>0)>B)fail("one side only rank");
 if(ta!==HA*A+KA*Q+(nC?Q-nC:0)||tb!==LB*B+HB*P+(nR?P-nR:0)||ta>Q*A||tb>B*P)fail("slab HH demand");
 if(records.length!==lam||kr.length!==A||kc.length!==B||rowBaseline.length!==A||colBaseline.length!==B)fail("record sizes");
 const rb=new Map(),cb=new Map(),rbr=new Set(rowBridge),cbr=new Set(colBridge),rf=new Set(rowFree),cf=new Set(colFree);
 if(rbr.size!==vB||cbr.size!==uA||rf.size!==LB||cf.size!==HA)fail("bridge and free sizes");
 for(let j=0;j<A;j++){if(rowBaseline[j].length!==vB)fail("row private length");for(let off of rowBaseline[j]){if(rb.has(off)||off<0||off>=lam)fail("row private overlap");rb.set(off,j)}}
 for(let i=0;i<B;i++){if(colBaseline[i].length!==uA)fail("col private length");for(let off of colBaseline[i]){if(cb.has(off)||off<0||off>=lam)fail("col private overlap");cb.set(off,i)}}
 for(let off=0;off<lam;off++){if(Number(rb.has(off))+Number(rbr.has(off))+Number(rf.has(off))!==1)fail("row offset partition");if(Number(cb.has(off))+Number(cbr.has(off))+Number(cf.has(off))!==1)fail("col offset partition")}
 if(new Set(crossAs).size!==sA||!crossAs.includes(0)||crossAs.some(x=>!rbr.has(x)&&!rf.has(x)))fail("cross A availability");
 if(new Set(crossBs).size!==sB||!crossBs.includes(0)||crossBs.some(x=>!cbr.has(x)&&!cf.has(x)))fail("cross B availability");
 let rr=Array(A).fill(0),cc=Array(B).fill(0),rs=Array(A).fill(0),cs=Array(B).fill(0);
 for(let off=0;off<lam;off++){let {R,C:S}=records[off];if(R.length+S.length!==2)fail("LL occupancy");
 if(R.length&&(rbr.has(off)||rb.has(off)&&R.some(j=>j!==rb.get(off)))||S.length&&(cbr.has(off)||cb.has(off)&&S.some(i=>i!==cb.get(off))))fail("LL private/bridge");
 let exR=R.length===2&&R[0]===R[1],exC=S.length===2&&S[0]===S[1];
 for(let j of R){if(j<0||j>=A||!Number.isInteger(j))fail("row src");rr[j]++;if(!exR)rs[j]++}
 for(let i of S){if(i<0||i>=B||!Number.isInteger(i))fail("col src");cc[i]++;if(!exC)cs[i]++}}
 for(let j=0;j<A;j++)if(rr[j]!==kr[j]||rs[j]>1||kr[j]>C-1-hR-Number(j<nR))fail("row cap");
 for(let i=0;i<B;i++)if(cc[i]!==kc[i]||cs[i]>1||kc[i]>C-1-hC-Number(i<nC))fail("col cap");
 // separate lower one-hole integer assignment h_R=0,h_C=3 for these exact C5 examples
 let Dl=C*P*Q-(lam+1)*M,X=lam*(A+B)-C*A*B,N=3*B;
 if(C!==5||N<X+Dl-C||N>X||3>Math.min(C-1,lam))fail("separate lower");
 return {C,M,P,Q,lam,D,cross:sA+sB,slabA:[ta,Q*A],slabB:[tb,B*P],LL:2*lam,threshold:2*lam,lowerH:[0,3],lowerWindow:[X+Dl-C,X],lowerN:N};
}

// Read Part01,Part02; verify records.map(checkChainAllocation). No rank computation.
function checkChainExtra(x){
 let {C,M,P,Q,lam,D,hRProfile,hCProfile,uA,vA,HA,KA,uB,vB,HB,LB,ta,tb,sA,sB,dA,dB,kr,kc,records,rowBaseline,colBaseline,rowBridge,colBridge,rowFree,colFree,crossAs,crossBs,repairA,repairKinds,alignBRowBaseline}=x;
 const A=P-1,B=Q-1,L=Math.ceil(C*P*Q/M),fail=s=>{throw new Error(s)};
 if(C!==5||P+Q!==M||P<C+1||Q<P||lam!==L-1||D!==C*P*Q-lam*M||D<=0||D>=C||2*D<=C)fail("critical");
 if(hRProfile.length!==A||hCProfile.length!==B||[...hRProfile,...hCProfile].some(x=>x<0||x>C-1))fail("profiles");
 let cR=Math.min(...hRProfile),mR=Math.max(...hRProfile),cC=Math.min(...hCProfile),mC=Math.max(...hCProfile);
 if(sA!==cC+1||sB!==cR+1||sA+sB+dA>C||dB!==0||dA!==repairA.length||dA!==repairKinds.length)fail("cross slots");
 if(uA+vA!==C-1||uB+vB!==C-1||Math.min(uA,vA,uB,vB)<0)fail("baseline");
 if(HA!==lam-uA*Q||KA!==lam-1-mC-vA*A||HB!==lam-1-mR-uB*B||LB!==lam-vB*P||Math.min(HA,KA,HB,LB)<0)fail("groups");
 let allowA=[],allowB=[];
 for(let g=cC+1;g<=mC;g++)allowA.push(Q-hCProfile.filter(h=>h>=g).length);
 for(let g=cR+1;g<=mR;g++)allowB.push(P-hRProfile.filter(h=>h>=g).length);
 if(KA+allowA.length>A||HB+allowB.length>B||allowA.some(x=>x<2)||allowB.some(x=>x<2))fail("scalar slab gate");
 if(ta!==HA*A+KA*Q+allowA.reduce((a,b)=>a+b,0)||tb!==LB*B+HB*P+allowB.reduce((a,b)=>a+b,0)||ta!==Q*A+dA||tb>B*P)fail("HH demand");
 let fullDel=repairKinds.filter(v=>v==="full").length,partialDel=repairKinds.filter(v=>v==="partial").length;
 if(fullDel+partialDel!==dA||fullDel>KA||partialDel>allowA.filter(x=>x>=3).length)fail("deletion group counts");
 if(records.length!==lam||kr.length!==A||kc.length!==B||rowBaseline.length!==A||colBaseline.length!==B)fail("record sizes");
 const rb=new Map(),cb=new Map(),rbr=new Set(rowBridge),cbr=new Set(colBridge),rf=new Set(rowFree),cf=new Set(colFree);
 if(rbr.size!==vB||cbr.size!==uA||rf.size!==LB||cf.size!==HA)fail("bridge/free sizes");
 for(let j=0;j<A;j++){if(rowBaseline[j].length!==vB)fail("row private length");for(let off of rowBaseline[j]){if(rb.has(off)||off<0||off>=lam)fail("row private overlap");rb.set(off,j)}}
 for(let i=0;i<B;i++){if(colBaseline[i].length!==uA)fail("col private length");for(let off of colBaseline[i]){if(cb.has(off)||off<0||off>=lam)fail("col private overlap");cb.set(off,i)}}
 for(let off=0;off<lam;off++){if(Number(rb.has(off))+Number(rbr.has(off))+Number(rf.has(off))!==1)fail("row offset partition");if(Number(cb.has(off))+Number(cbr.has(off))+Number(cf.has(off))!==1)fail("col partition")}
 if(new Set([...crossAs,...repairA]).size!==sA+dA||!crossAs.includes(0)||[...crossAs,...repairA].some(x=>!rbr.has(x)&&!rf.has(x)))fail("cross A availability");
 if(new Set(crossBs).size!==sB||!crossBs.includes(0)||crossBs.some(x=>!cbr.has(x)&&!cf.has(x)))fail("cross B availability");
 if(repairA.some(x=>!rf.has(x))){if(!alignBRowBaseline||uB>uA||cb.has(0)||crossBs.some(x=>cb.has(x)))fail("opposite baseline alignment");if(lam-1-uB*B-cR < mR-cR)fail("aligned B external groups");}
 let rr=Array(A).fill(0),cc=Array(B).fill(0),rs=Array(A).fill(0),cs=Array(B).fill(0);
 for(let off=0;off<lam;off++){let {R,C:S}=records[off];if(R.length+S.length!==2)fail("LL occupancy");
 if(R.length&&(rbr.has(off)||rb.has(off)&&R.some(j=>j!==rb.get(off)))||S.length&&(cbr.has(off)||cb.has(off)&&S.some(i=>i!==cb.get(off))))fail("LL private/bridge");
 let exR=R.length===2&&R[0]===R[1],exC=S.length===2&&S[0]===S[1];
 for(let j of R){if(j<0||j>=A||!Number.isInteger(j))fail("row src");rr[j]++;if(!exR)rs[j]++}
 for(let i of S){if(i<0||i>=B||!Number.isInteger(i))fail("col src");cc[i]++;if(!exC)cs[i]++}}
 for(let j=0;j<A;j++)if(rr[j]!==kr[j]||rs[j]>1||kr[j]>C-1-hRProfile[j])fail("row cap");
 for(let i=0;i<B;i++)if(cc[i]!==kc[i]||cs[i]>1||kc[i]>C-1-hCProfile[i])fail("col cap");
 let Dl=C*P*Q-(lam+1)*M,X=lam*(A+B)-C*A*B,N=3*B;if(N<X+Dl-C||N>X||3>Math.min(C-1,lam))fail("separate lower");
 return {C,M,P,Q,lam,D,crossSpecial:sA+sB,crossRepair:dA,slabA:[ta-dA,Q*A],slabB:[tb,B*P],LL:2*lam,threshold:2*lam,repairA,alignBRowBaseline,lowerH:[0,3],lowerWindow:[X+Dl-C,X],lowerN:N};
}

// records.map(checkChainExtra) on literal JSON.
function checkC5(manifest,partialRecords,directRecords,extraRecords){
 const C=5,products=new Set();function rec(rem,m,p,n){if(!rem){if(n>=2)products.add(p);return}for(let x=m;x<=rem;x++)rec(rem-x,x,p*(x+1),n+1)}
 rec(C+1,1,1,0);if(JSON.stringify([...products].sort((a,b)=>a-b))!==JSON.stringify(manifest.products))throw "products";
 let seen=new Set(),key=(M,P,lam)=>[M,P,lam].join(",");
 function add(M,P,lam){let z=key(M,P,lam);if(seen.has(z))throw "duplicate "+z;seen.add(z)}
 for(let [M,P,lam,h,z] of manifest.whole){
  let Q=M-P,A=P-1,B=Q-1,L=Math.ceil(C*P*Q/M),D=C*P*Q-(L-1)*M,Dl=C*P*Q-lam*M,X=(lam-1)*(A+B)-C*A*B,N=h*A+z*B;
  if(!products.has(M)||P<C+1||P>Q||lam!==L&&lam!==L-1||lam===L-1&&D<C||h<0||h>Math.min(C-1,lam-1)||z<0||z>Math.min(C-1,lam-1)||N<Math.min(X,X+Dl-C)||N>Math.max(X,X+Dl-C))throw "whole "+key(M,P,lam);add(M,P,lam)
 }
 for(let x of manifest.partial){let w=partialRecords.find(r=>r.C===C&&r.M===x.M&&r.P===x.P&&r.lam===x.lam);if(!w)throw "partial missing";checkPartialRecord(w);add(x.M,x.P,x.lam)}
 for(let x of manifest.chain){
  let Q=x.M-x.P,L=Math.ceil(C*x.P*Q/x.M),D=C*x.P*Q-(L-1)*x.M;
  if(!products.has(x.M)||x.P<C+1||x.P>Q||x.lam!==L-1||x.D!==D||D>=C||2*D<=C)throw "chain scope";
  let w=(x.kind==="direct"?directRecords:extraRecords).find(r=>r.C===C&&r.M===x.M&&r.P===x.P&&r.lam===x.lam);if(!w)throw "chain missing";
  if(x.kind==="direct")checkChainAllocation(w);else if(x.kind==="extra")checkChainExtra(w);else throw "kind";
  add(x.M,x.P,x.lam);
 }
 let count=0,pairs=0;
 for(let M of products)for(let P=C+1;P<=M/2;P++){pairs++;let Q=M-P,L=Math.ceil(C*P*Q/M);for(let l of [L,L-1]){count++;if(!seen.has(key(M,P,l)))throw "missing";}}
 if(count!==manifest.count||count!==seen.size)throw "coverage";
 return {products:manifest.products,pairs,count,whole:manifest.whole.length,partial:manifest.partial.length,chain:manifest.chain.length};
}

// checkC5(manifest,partialRecords,directRecords,extraRecords); literal referenced source arrays, combine direct Parts01+02.