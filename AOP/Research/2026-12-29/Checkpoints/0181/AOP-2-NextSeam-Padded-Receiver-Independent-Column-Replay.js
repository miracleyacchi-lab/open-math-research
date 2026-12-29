// Independent columnwise reconstruction and incremental elimination, GF1009. Call replay(raw, fileIndex).
function replay(r,i){
const P=1009, mod=x=>(x%P+P)%P;
function rankColumns(cols){const basis={};let rank=0;for(let v of cols){v=v.map(mod);for(let i=0;i<v.length;i++){if(!v[i])continue;if(basis[i]){const a=basis[i],v0=v[i];for(let k=i;k<v.length;k++)v[k]=mod(v[k]-v0*a[k]);}else{let inv=1;while(mod(inv*v[i])!==1)inv++;for(let k=i;k<v.length;k++)v[k]=mod(inv*v[k]);basis[i]=v;rank++;break;}}}return rank;}
function kron3(x,y,z){return x.flatMap(a=>y.flatMap(b=>z.map(c=>mod(a*b*c))))}
function unit(n,k){return Array.from({length:n},(_,i)=>+(i===k))}
let cols=[];
if(i===1){for(const m of r.marks){for(const side of [0,1])for(const second of [0,1]){let col=[];for(let k=0;k<4;k++){let t=k+1;let [z0,z1,z2,z3,z4,z5]=m.z,y=m.y,z=side?[z0,z2,t*t*z1-z3,t*t*t*z1-t*z3-z4,t**4*z1-t*z4-z5]:[0,0,...y],f=m.x[k]*(second?(side?t:t*t):1);col.push(...z.map(a=>mod(a*f)));}cols.push(col);}}}
else if(i<=3){for(const m of r.marks){for(let k=0;k<3;k++)cols.push(kron3(unit(3,k),m.y,m.z));for(let k=0;k<r.b;k++)cols.push(kron3(m.x,unit(r.b,k),m.z));for(let k=0;k<r.b;k++)cols.push(kron3(m.x,m.y,unit(r.b,k)));}}
else{for(const m of r.A)for(let k=0;k<r.c;k++)cols.push(kron3(m.x,m.y,unit(r.c,k)));for(const m of r.B)for(let k=0;k<r.b;k++)cols.push(kron3(m.x,unit(r.b,k),m.z));}
return {i,rank:rankColumns(cols),expect:r.rank,shape:[cols[0].length,cols.length]};}