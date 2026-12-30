
function checkD1(x){
 let {C,M,P,Q,lam,D,u,v,H,L,k,hR,hC,rowSlots,rowBaseline,colBaseline,rowBridge,colBridge,rowFree,colFree,crossAs,repairA,crossBs,repairB,partialA,relay}=x;
 const A=P-1,B=Q-1,L0=Math.ceil(C*P*Q/M),fail=s=>{throw new Error(s)};
 if(C!==7||P+Q!==M||P<C+1||Q<C+1||lam!==L0-1||D!==C*P*Q-lam*M||D!==1||k*D<=C)fail("critical");
 if(u+v!==C-1||H!==lam-u*Q||L!==lam-v*P||H<1||H>=Q||L<1||L>=P)fail("shared baseline");
 if(hR.length!==A||hC.length!==B||[...hR,...hC].some(x=>x<0||x>C-1))fail("mixed profiles");
 const cR=Math.min(...hR),mR=Math.max(...hR),cC=Math.min(...hC),mC=Math.max(...hC);
 const rb=new Map(),cb=new Map(),rbr=new Set(rowBridge),cbr=new Set(colBridge),rf=new Set(rowFree),cf=new Set(colFree);
 if(rbr.size!==v||cbr.size!==u||rf.size!==L||cf.size!==H||!rf.has(0)||!cf.has(0))fail("bridge/free");
 for(let j=0;j<A;j++){if(rowBaseline[j].length!==v)fail("row list");for(let s of rowBaseline[j]){if(rb.has(s)||s<=0||s>=lam)fail("row overlap");rb.set(s,j)}}
 for(let i=0;i<B;i++){if(colBaseline[i].length!==u)fail("col list");for(let r of colBaseline[i]){if(cb.has(r)||r<=0||r>=lam)fail("col overlap");cb.set(r,i)}}
 for(let off=0;off<lam;off++){if(Number(rb.has(off))+Number(rbr.has(off))+Number(rf.has(off))!==1)fail("row partition");if(Number(cb.has(off))+Number(cbr.has(off))+Number(cf.has(off))!==1)fail("col partition")}
 if(new Set([...crossAs,...repairA]).size!==cC+1+repairA.length||crossAs.length!==cC+1||!crossAs.includes(0)||crossAs.some(s=>!rbr.has(s)&&!rf.has(s))||repairA.some(s=>s===0||!rf.has(s)))fail("cross A");
 if(new Set([...crossBs,...repairB]).size!==cR+1+repairB.length||crossBs.length!==cR+1||!crossBs.includes(0)||crossBs.some(s=>!cbr.has(s)&&!cf.has(s))||repairB.some(s=>s===0||!cf.has(s)))fail("cross B");
 if(partialA.length!==mC-cC||new Set(partialA).size!==partialA.length||partialA.some(s=>s===0||rb.has(s)||crossAs.includes(s)||repairA.includes(s)))fail("A partial labels");
 let KA=L+v-1-mC,HB=H+u-1-mR,allowA=[],allowB=[];for(let g=cC+1;g<=mC;g++)allowA.push(Q-hC.filter(y=>y>=g).length);for(let g=cR+1;g<=mR;g++)allowB.push(P-hR.filter(y=>y>=g).length);
 if(KA<repairA.length||HB<repairB.length||KA+(mC-cC)>A||HB+(mR-cR)>B||allowA.some(x=>x<2)||allowB.some(x=>x<2))fail("endpoint groups");
 let ta=H*A+KA*Q+allowA.reduce((a,b)=>a+b,0),tb=L*B+HB*P+allowB.reduce((a,b)=>a+b,0);
 if(ta-repairA.length!==Q*A||tb-repairB.length!==B*P)fail("endpoint rank sign");
 let rr=Array(A).fill(0),cc=Array(B).fill(0);if(rowSlots.length!==lam)fail("LL count");
 for(let off=0;off<lam;off++){let {R,C:S}=rowSlots[off];if(R.length+S.length!==2)fail("LL cover");
 if(R.length&&(R.length!==2||R[0]!==R[1]||rbr.has(off)||rb.has(off)&&rb.get(off)!==R[0]))fail("row exclusive private");
 if(S.length&&(S.length!==2||S[0]!==S[1]||cbr.has(off)||cb.has(off)&&cb.get(off)!==S[0]))fail("col exclusive private");
 for(let j of R){if(j<0||j>=A)fail("row idx");rr[j]++;}for(let i of S){if(i<0||i>=B)fail("col idx");cc[i]++;}}
 for(let j=0;j<A;j++)if(rr[j]!==C-1-hR[j])fail("row capacity");for(let i=0;i<B;i++)if(cc[i]!==C-1-hC[i])fail("col capacity");
 if(relay.length!==k-2)fail("relay count");let prevRight=false,leftLast=-1;
 for(let z=0;z<relay.length;z++){
 let g=relay[z];if(g.g!==z+2)fail("index");
 let left=!!(g.dOut.length||g.fIn.length||g.g<=3);if(!left)prevRight=true;else{if(prevRight)fail("center order");leftLast=z;}
 if(left&&(g.dIn.length||g.fOut.length)||!left&&(g.dOut.length||g.fIn.length))fail("region");
 if(g.dOut.some(s=>!rf.has(s))||g.dIn.some(r=>!cf.has(r))||g.fIn.some(r=>!cbr.has(r))||g.fOut.some(s=>!rbr.has(s)))fail("relay labels");
 if(g.fIn.length>Math.min(u,D-1+g.dOut.length,Q-H-1)||g.fOut.length>Math.min(v,D-1+g.dIn.length,P-L-1))fail("projection");
 }
 if(leftLast<0||leftLast===relay.length-1||relay[leftLast].dOut.length||relay[leftLast+1].dIn.length)fail("central deletions");
 let edge=[crossAs.length+repairA.length+u-relay[0].fIn.length];
 for(let z=0;z<relay.length-1;z++){let a=relay[z],b=relay[z+1];edge.push(v-a.fOut.length+u-b.fIn.length+a.dOut.length+b.dIn.length)}
 edge.push(v-relay.at(-1).fOut.length+crossBs.length+repairB.length);
 if(edge.some(e=>e>C))fail("cross capacity");
 let Dl=C*P*Q-L0*M,X=(L0-1)*(A+B)-C*A*B,N=5*B;if(N<X+Dl-C||N>X||5>Math.min(C-1,L0-1))fail("lower signed gate");
 return {C,M,P,Q,lam,D,k,threshold:k*lam,HH:[ta-repairA.length,Q*A,tb-repairB.length,B*P],LL:2*lam,edges:edge,lowerH:[0,5],lowerWindow:[X+Dl-C,X],lowerN:N}
}

// checkD1(literal).