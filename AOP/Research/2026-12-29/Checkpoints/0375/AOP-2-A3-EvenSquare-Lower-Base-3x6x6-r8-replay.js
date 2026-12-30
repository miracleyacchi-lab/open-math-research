// Node.js replay: node AOP-2-A3-EvenSquare-Lower-Base-3x6x6-r8-replay.js RAW.json
// Exact GF arithmetic; no random search.
const fs = require('fs');
const raw = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const {a,b,c,r,mod,marks} = raw;
if (a!==3||b!==6||c!==6||r!==8||mod!==1009||marks.length!==r) throw Error('scope');
for(let t=2;t*t<=mod;t++) if(mod%t===0) throw Error('prime');
const nr=a*b*c,nc=r*(a+b+c);
let mat=Array.from({length:nr},()=>Array(nc).fill(0)); let col=0;
for (const {x,y,z} of marks) {
  if(x.length!==a||y.length!==b||z.length!==c||![x,y,z].every(v=>v.some(t=>t%mod!==0))) throw Error('mark');
  for(let axis=0;axis<3;axis++) for(let pos=0;pos<[a,b,c][axis];pos++){
    for(let i=0;i<a;i++)for(let j=0;j<b;j++)for(let k=0;k<c;k++){
      const val=axis===0?(i===pos?y[j]*z[k]:0):axis===1?(j===pos?x[i]*z[k]:0):(k===pos?x[i]*y[j]:0);
      mat[(i*b+j)*c+k][col]=((val%mod)+mod)%mod;
    } col++;
  }
}
const pow=(x,n)=>{let q=1;while(n){if(n&1)q=q*x%mod;x=x*x%mod;n>>=1}return q};
let rank=0,piv=[],prow=[],ord=Array.from({length:nr},(_,i)=>i);
for(let j=0;j<nc&&rank<nr;j++){
  let i=rank;while(i<nr&&mat[i][j]===0)i++;if(i===nr)continue;
  [mat[i],mat[rank]]=[mat[rank],mat[i]];[ord[i],ord[rank]]=[ord[rank],ord[i]];
  piv.push(j);prow.push(ord[rank]);let iv=pow(mat[rank][j],mod-2);
  for(let k=j;k<nc;k++)mat[rank][k]=mat[rank][k]*iv%mod;
  for(let ii=rank+1;ii<nr;ii++){let f=mat[ii][j];if(!f)continue;
    for(let k=j;k<nc;k++){mat[ii][k]=(mat[ii][k]-f*mat[rank][k])%mod;if(mat[ii][k]<0)mat[ii][k]+=mod;}}
  rank++;
}
if(rank!==104||rank!==raw.rank||JSON.stringify(piv)!==JSON.stringify(raw.pivot_columns_zero_based)||JSON.stringify(prow)!==JSON.stringify(raw.pivot_input_rows_zero_based)) throw Error('mismatch');
console.log(JSON.stringify({a,b,c,r,rows:nr,columns:nc,mod,rank,expected:r*(a+b+c-2),pivot_columns_zero_based:piv,pivot_input_rows_zero_based:prow,pass:true}));
