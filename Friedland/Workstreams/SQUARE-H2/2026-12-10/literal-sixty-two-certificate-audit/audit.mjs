import {readFileSync} from 'node:fs';
import {join} from 'node:path';
function audit(sources){
 const need=(v,msg)=>{if(!v)throw Error(msg)};
 const mod=x=>Number((x%101n+101n)%101n);
 const arr=(s,key)=>{let m=s.match(new RegExp("\\b"+key+"\\s*(?::[^\\n]*?)?\\s*:=\\s*#\\[([^\\]]*)\\]"));need(m,"missing "+key);return m[1].trim()?m[1].split(",").map(x=>BigInt(x.trim())):[]};
 let out={jet:[],cross:[],dependencyEntries:0,jetSupport:0,pivots:0,stages:0,crossEntries:0,crossSupport:0,crossTerms:0};
 for(const [path,src] of sources){
 if(path.includes("SatelliteCrossData")){
 for(const m of src.matchAll(/private def d(\d+) : Data (\d+) (\d+) (\d+) (\d+) (\d+) := \{([\s\S]*?)\}\s*private def inv\1 : Array ℤ := #\[([\s\S]*?)\]([\s\S]*?)#print axioms tile\1/g)){
 let [id,b,c,R,S,E]=m.slice(1,7).map(Number),a=m[7],inv=m[8].trim().split(",").map(Number),n=3*b*c;
 let [rx,ry,sx,sz,py,pz]=["rx","ry","sx","sz","py","pz"].map(k=>arr(a,k).map(Number));
 let [kr,ks]=m[9].match(/respects (\d+) (\d+) d/).slice(1).map(Number);
 need(R*c+S*b+3*E===n&&inv.length===n*n,"cross shape "+id);
 need([rx.length,ry.length,sx.length,sz.length,py.length,pz.length].join()==[R*3,R*b,S*3,S*c,E*b,E*c].join(),"cross factors "+id);
 let allowed=(k,t,j)=>k===0?t===j:k===1?Math.floor(j/2)===Math.floor(t/3):true;
 for(const [kind,f,N,w] of [[kr,ry,R,b],[ks,sz,S,c]])for(let t=0;t<N;t++)for(let j=0;j<w;j++){
 need(allowed(kind,t,j)||f[t*w+j]===0,"cross support "+id);
 need(kind!==0||t!==j||f[t*w+j]===1,"cross singleton normalization "+id);out.crossSupport++;
 }
 for(let q=0;q<n;q++){let a=Math.floor(q/(b*c)),j=Math.floor(q/c)%b,k=q%c;
 let v=[];for(let t=0;t<R;t++)v.push([t*c+k,rx[t*3+a]*ry[t*b+j]]);for(let t=0;t<S;t++)v.push([R*c+t*b+j,sx[t*3+a]*sz[t*c+k]]);for(let t=0;t<E;t++)v.push([R*c+S*b+3*t+a,py[t*b+j]*pz[t*c+k]]);
 for(let l=0;l<n;l++){let sum=0;for(let [p,z] of v)sum+=z*inv[p*n+l];need(sum%101===(q===l?1:0),"cross product "+id);out.crossEntries++;out.crossTerms+=v.length}}
 out.cross.push({id,n});
 }continue;
 }
 for(const mat of src.matchAll(/namespace Tile(\d+)\n([\s\S]*?)\nend Tile\d+/g)){
 let id=+mat[1],s=mat[2], [h,t,j,e,f,p]=s.match(/Data (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) :=/).slice(1).map(Number),[br,fr]=s.match(/StagesOK sel (\d+) (\d+) :=/).slice(1).map(Number);
 let b=h+2*j,c=b+e,r=t+3*j,n=3*b*c,w=3+b+c,own=r*w,orig=own+f+3*p;
 let [x,y,z,dy,dz,py,pz,dep,cols,swaps]=["x","y","z","dy","dz","py","pz","dep","cols","swaps"].map(k=>arr(s,k));cols=cols.map(Number);swaps=swaps.map(Number);
 need([x.length,y.length,z.length,dy.length,dz.length,py.length,pz.length,dep.length,cols.length,swaps.length].join()==[3*r,b*r,c*r,b*r,c*r,b*p,c*p,63*j,n,n].join(),"jet shape "+id);
 let v0=3*h-2*t,C0=3*h*h-t*(2*h+1),D0=C0+2*v0*j+e*(3*h-t+3*j);
 need([3,4,5,6].includes(h)&&t===(h===6?8:h),"anchor "+id);
 need(br===n-D0&&fr===(j===3?C0:0)&&f===(j===3?3*h*h:0)&&p===Math.ceil((n-br-3*j-fr)/3),"jet budget "+id);
 need(j<3?e<=2:j===3&&e===0,"tile type "+id);
 const allow=(s,k)=>s<t?(h===6?k<h:k===s):(k>=h&&Math.floor((k-h)/2)===Math.floor((s-t)/3));
 for(let u=0;u<r;u++)for(const [v,d,l] of [[y,dy,b],[z,dz,c]])for(let k=0;k<l;k++){
 need(allow(u,k)||v[u*l+k]===0n,"jet support "+id);
 need(!(u<t||k>=h)||d[u*l+k]===0n,"jet perturb "+id);
 need(!(h!==6&&u<t&&k===u)||v[u*l+k]===1n,"jet singleton "+id);out.jetSupport++;
 }
 const stage=u=>u<own?0:u<own+f?j+1:u<orig?j+2+Math.floor((u-own-f)/3):1+Math.floor((u-orig)/3);
 const expected=k=>k<br?0:k<br+3*j?1+Math.floor((k-br)/3):k<br+3*j+fr?j+1:j+2+Math.floor((k-br-3*j-fr)/3);
 need(new Set(cols).size===n,"jet duplicate "+id);
 for(let k=0;k<n;k++){need(cols[k]>=0&&cols[k]<orig+3*j&&stage(cols[k])===expected(k),"stage "+id);out.stages++;}
 const local=(u,l)=>{let k=l%7,s=t+3*Math.floor(u/3)+Math.floor(l/7);return s*w+(k<3?k:k<5?3+h+2*Math.floor(u/3)+k-3:3+b+h+2*Math.floor(u/3)+k-5)};
 const entry=(row,col,deriv=false)=>{
 let i=Math.floor(row/(b*c)),k=Math.floor(row/c)%b,l=row%c;
 if(col<own){let s=Math.floor(col/w),a=col%w,X=x[s*3+i],Y=y[s*b+k],Z=z[s*c+l],Y1=dy[s*b+k],Z1=dz[s*c+l];return a<3?(a===i?(deriv?Y1*Z+Y*Z1:Y*Z):0n):a<3+b?(a-3===k?X*(deriv?Z1:Z):0n):(a-3-b===l?X*(deriv?Y1:Y):0n);}
 if(deriv)return 0n;
 if(col<own+f)return k<h&&l<h&&col-own===i*h*h+k*h+l?1n:0n;
 let s=Math.floor((col-own-f)/3),a=(col-own-f)%3;return a===i?py[s*b+k]*pz[s*c+l]:0n;
 };
 const short=(row,u,deriv)=>{let sum=0n;for(let l=0;l<21;l++)sum+=entry(row,local(u,l),deriv)*dep[u*21+l];return sum;};
 let M=[];for(let row=0;row<n;row++){let jets=[];for(let u=0;u<3*j;u++){need(short(row,u,false)===0n,"integer kernel "+id);out.dependencyEntries++;jets.push(short(row,u,true));}M.push(Int32Array.from(cols.map(col=>mod(col<orig?entry(row,col):jets[col-orig]))));}
 for(let k=0;k<n;k++){let p=swaps[k];need(p>=k&&p<n,"pivot range "+id);[M[k],M[p]]=[M[p],M[k]];let pivot=M[k][k];need(pivot!==0,"zero pivot "+id);for(let i=k+1;i<n;i++){let z=M[i][k];if(!z)continue;for(let l=k;l<n;l++)M[i][l]=((pivot*M[i][l]-z*M[k][l])%101+101)%101;}out.pivots++;}
 for(let i=0;i<n;i++){need(M[i][i]!==0,"diag "+id);for(let k=0;k<i;k++)need(M[i][k]===0,"lower "+id);}
 out.jet.push({id,n,h,j,e});
 }}
 need(out.jet.length===40&&new Set(out.jet.map(x=>x.id)).size===40&&new Set(out.jet.map(x=>[x.h,x.j,x.e].join())).size===40,"jet coverage");
 need(out.cross.length===22&&new Set(out.cross.map(x=>x.id)).size===22,"cross coverage");
 out.jet.sort((a,b)=>a.id-b.id);out.cross.sort((a,b)=>a.id-b.id);
 return out;
}
const paths=[
  "Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates0.lean",
  "Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates1.lean",
  "Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates2.lean",
  "Friedland/Research/2026-12-08/uniform-satellite-overmark/LeanTemplates/Templates3.lean",
  "ResearchVerification/Friedland/SatelliteJetDataPilot.lean",
  "ResearchVerification/Friedland/SatelliteCrossData0.lean",
  "ResearchVerification/Friedland/SatelliteCrossData1.lean",
  "ResearchVerification/Friedland/SatelliteCrossData2.lean",
  "ResearchVerification/Friedland/SatelliteCrossData3.lean"
];
console.log(JSON.stringify(audit(paths.map(p=>[p,readFileSync(join(process.argv[2]||'.',p),'utf8')])),null,2));
