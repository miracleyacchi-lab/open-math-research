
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