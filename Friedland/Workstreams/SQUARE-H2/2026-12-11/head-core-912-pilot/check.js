'use strict';
const fs=require('node:fs');
function replay(raw) {
const rows=raw.trim().split(/\n/).map(l=>l.trim().split(/\s+/).map(Number));
const [A,m,r,p]=rows.shift(),q=4,h=4,k=6;
if(A!==9||m!==12||r!==42||p!==1009||rows.length!==42||rows.some(x=>x.length!==33||x.some(y=>!Number.isInteger(y)||y<0||y>=p)))throw Error("format");
const F=rows.map(x=>[x.slice(0,A),x.slice(A,A+m),x.slice(A+m)]);
const core=[8,9,10,11],head=b=>[2*b,2*b+1],range=n=>Array.from({length:n},(_,i)=>i),pure=b=>range(A).map(t=>b*A+t),marks=range(k).map(t=>q*A+t);
const pdata=[],mdata=[];
for(let b=0;b<q;b++)for(const t of pure(b)){const [x,y,z]=F[t],idx=[...head(b),...core];for(let j=0;j<8;j++)if(!head(b).includes(j)&&(y[j]||z[j]))throw Error("pure support");pdata.push(...x,...idx.map(j=>y[j]),...idx.map(j=>z[j]));}
for(const t of marks){const [x,y,z]=F[t];if(y.slice(0,8).some(Boolean)||z.slice(0,8).some(Boolean))throw Error("marks support");mdata.push(...x,...core.map(j=>y[j]),...core.map(j=>z[j]));}
const triples=(ys,zs)=>range(A).flatMap(i=>ys.flatMap(j=>zs.map(l=>[i,j,l])));
const entry=([t,arm,d],[i,j,l])=>{const [x,y,z]=F[t];return arm===0?(d===i?y[j]*z[l]:0):arm===1?(d===j?x[i]*z[l]:0):(d===l?x[i]*y[j]:0)};
const eqs=(ts,ys,zs)=>ts.flatMap(t=>[...range(A).map(i=>[t,0,i]),...ys.map(j=>[t,1,j]),...zs.map(l=>[t,2,l])]);
const matrix=(eq,coords)=>eq.map(e=>coords.map(v=>entry(e,v)%p));
function eliminate(M,n){M=M.map(x=>x.slice());let rank=0;
for(let j=0;j<n&&rank<M.length;j++){let u=rank;while(u<M.length&&M[u][j]===0)u++;if(u===M.length)continue;[M[u],M[rank]]=[M[rank],M[u]];let v=M[rank][j];for(let i=rank+1;i<M.length;i++){let z=M[i][j];if(!z)continue;for(let c=j;c<M[i].length;c++)M[i][c]=((v*M[i][c]-z*M[rank][c])%p+p)%p;}rank++}return {M,rank};}
const C=matrix(eqs(marks,core,core),triples(core,core));const R=eliminate(C,144);
let stack=C.map(x=>x.slice()),locals=[],cross=[];
for(let b=0;b<q;b++){let hd=head(b),idx=[...hd,...core];let border=range(A).flatMap(i=>[...hd.flatMap(j=>idx.map(l=>[i,j,l])),...core.flatMap(j=>hd.map(l=>[i,j,l]))]);let coords=[...border,...triples(core,core)];
let eq=[...eqs(pure(b),idx,idx),...marks.flatMap(t=>[...hd.map(j=>[t,1,j]),...hd.map(l=>[t,2,l])])];let e=eliminate(matrix(eq,coords),180);
if(e.rank!==180||e.M.slice(180).some(row=>row.slice(0,180).some(Boolean)))throw Error("local failure");
stack.push(...e.M.slice(180).map(row=>row.slice(180)));locals.push({b,rows:eq.length,columns:coords.length,borderRank:e.rank,residualRows:eq.length-180});}
let S=eliminate(stack,144);if(S.rank!==144)throw Error("stack failure");
for(let b=0;b<q;b++)for(let c=0;c<q;c++)if(b!==c){let eq=[...pure(b).flatMap(t=>head(c).map(l=>[t,2,l])),...pure(c).flatMap(t=>head(b).map(j=>[t,1,j]))];let e=eliminate(matrix(eq,triples(head(b),head(c))),36);if(e.rank!==36)throw Error("cross failure");cross.push({b,c,rank:e.rank});}
return {pdata,mdata,summary:{coreRank:R.rank,locals,stackRows:stack.length,stackRank:S.rank,cross}};
}
const r=replay(fs.readFileSync(process.argv[2],'utf8'));
const lean=fs.readFileSync(process.argv[3],'utf8');
for (const [name,expected] of [['marks',r.mdata],['pure',r.pdata]]) {const m=lean.match(new RegExp(name+' := #\\[([\\s\\S]*?)\\]'));if(!m)throw Error(name);const actual=m[1].split(',').map(x=>Number(x.trim()));if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error(name+' mismatch');}
console.log(JSON.stringify(r.summary,null,2));
