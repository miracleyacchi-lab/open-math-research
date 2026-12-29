// Independent exact GF31, base64-style six-bit lanes, no original bitplane algorithm. node file.mjs literal.json [part2 ...]
import fs from 'node:fs';
const replay=(c)=>{
const P=31, dims=c.dimensions, A=c.Aaxis,B=c.Baxis;const total=dims.reduce((p,d)=>p*d,1),cols=[];
for(const f of c.fullFactors){if(f.some((v,i)=>v.length!==dims[i]||!v[0]))throw Error("full pivot");for(let a=0;a<dims.length;a++)for(let j=a===B?0:1;j<dims[a];j++)cols.push({f,a,j});}
for(const f of c.alphaFibers){if(f.some((v,i)=>i!==A&&(!v||v.length!==dims[i]||!v.some(Boolean))))throw Error("fiber label");for(let j=0;j<dims[A];j++)cols.push({f,a:A,j});}
const N=c.rank,rr=c.selectedRowIndices,cc=c.selectedColumnIndices;if(total!==c.matrixRows||cols.length!==c.matrixColumns||rr.length!==N||cc.length!==N||new Set(rr).size!==N||new Set(cc).size!==N||rr.some(x=>x<0||x>=total)||cc.some(x=>x<0||x>=cols.length))throw Error("shape");
let low=0n;const shifts=[];for(let j=0;j<N;j++){const sh=6n*BigInt(j);shifts.push(sh);low|=31n<<sh;}const high=(low/31n)*32n;
const add=(x,y)=>{const z=x+y;return (z&low)+((z&high)>>5n);};
for(let x=0;x<32;x++)for(let y=0;y<32;y++)if(Number(add(BigInt(x),BigInt(y)))%31!==(x+y)%31)throw Error("GF31");
const rows=rr.map(k=>{let coord=[];for(let a=dims.length-1;a>=0;a--){coord[a]=k%dims[a];k=Math.floor(k/dims[a]);}let packed=0n;for(let j=N-1;j>=0;j--){const {f,a,j:l}=cols[cc[j]];let val=0;if(coord[a]===l){val=1;for(let i=0;i<dims.length;i++)if(i!==a)val=val*f[i][coord[i]]%31;}packed=(packed<<6n)|BigInt(val);}return packed;});
const at=(row,j)=>Number(row>>shifts[j]&31n)%31;const inv=Array(31).fill(0);for(let v=1;v<31;v++)for(let w=1;w<31;w++)if(v*w%31===1)inv[v]=w;
let sign=1,det=1,swaps=0,pivots=[];for(let j=0;j<N;j++){let i=j;while(i<N&&!at(rows[i],j))i++;if(i===N)throw Error("zero selected minor at "+j);if(i!==j){const t=rows[j];rows[j]=rows[i];rows[i]=t;sign=-sign;swaps++;}const pivot=at(rows[j],j),q=inv[pivot];pivots.push(pivot);det=det*pivot%31;const mult=[0n,rows[j]];for(let v=2;v<31;v++)mult[v]=add(mult[v-1],mult[1]);for(let i=j+1;i<N;i++){const x=at(rows[i],j);if(x)rows[i]=add(rows[i],mult[(31-x)*q%31]);}}
det=(sign*det+31)%31;return{case:c.case,rows:total,columns:cols.length,rank:N,det,swaps,pivotsMatch:JSON.stringify(pivots)===JSON.stringify(c.pivots),pass:det===c.determinantModPrime};};
const c=JSON.parse(process.argv.slice(2).map(p=>fs.readFileSync(p,'utf8')).join(''));const r=replay(c);console.log(JSON.stringify(r));if(!r.pass)process.exit(1);
