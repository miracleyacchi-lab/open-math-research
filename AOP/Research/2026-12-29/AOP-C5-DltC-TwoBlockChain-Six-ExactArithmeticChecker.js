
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