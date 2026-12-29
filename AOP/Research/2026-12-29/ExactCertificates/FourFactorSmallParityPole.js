const P=251;
const mod=x=>(x%P+P)%P;
function inverse(x){let r=1;for(let k=0;k<P-2;k++)r=mod(r*x);return r}
function det(M) {let a=M.map(row=>row.map(mod)),n=a.length,s=1;for(let j=0;j<n;j++){let i=j;while(i<n&&!a[i][j])i++;if(i===n)return 0;if(i!==j){[a[i],a[j]]=[a[j],a[i]];s=-s}const u=a[j][j],v=inverse(u);s=mod(s*u);for(let k=j+1;k<n;k++){const f=mod(a[k][j]*v);for(let l=j+1;l<n;l++)a[k][l]=mod(a[k][l]-f*a[j][l]);a[k][j]=0}}return mod(s)}
function base(x, diff=-1) {const c=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let d=0;d<2;d++) {let z=1;for(const[i,u] of [a,b,d].entries())z*=diff===i?u:(u?x[i]:1);c.push(mod(z))}return c}
const scalar=(x,i,diff=-1)=>{let z=1;for(let j=0;j<3;j++)if(j!==i && j!==diff)z*=x[j];return diff===i?0:mod(z)};
const sub=(a,b)=>a.map((v,i)=>mod(v-b[i]));
const trans=A=>A[0].map((_,i)=>A.map(v=>v[i]));
function caseDet(B,O,chosen){
 const S=3+chosen.length, K=2*(S+1);
 const points=B.concat(chosen.map(i=>O[i]));
 const physical=(v,mark,deriv)=>{
   let R=deriv>=3?Array(8).fill(0):base(v,deriv);
   for(let e=0;e<chosen.length;e++) {
     const d=chosen[e];
     if(deriv>=3)R.push(Number(deriv===e+3),deriv===e+3?scalar(v,d):0);
     else if(mark===e+4) R.push(Number(deriv===-1),scalar(v,d,deriv));
     else R.push(0,0);
   }
   return R;
 };
 const columns=[];
 const lift=(v,w)=>v.flatMap(y=>w.map(z=>mod(y*z)));
 for(const [i,v] of points.entries()) for(let j=0;j<S;j++)
   columns.push(lift(physical(v,i,-1),Array.from({length:S},(_,k)=>Number(k===j))));
 for(const [i,v] of points.entries()) for(let j=0;j<S;j++)
   columns.push(lift(physical(v,i,j),Array.from({length:S},(_,k)=>Number(i===S||k===i))));
 if(columns.length!==K*S)throw "bad shape";
 return det(trans(columns));
}
function poleTests(B) {
 const result=[];
 for(let e=0;e<3;e++) {
    const oth=[0,1,2].filter(j=>j!==e);
    for(let t of [7,-7]) {
       let v=[t,t,t],w=[-t,-t,-t];v[e]=w[e]=11;
       result.push(det(trans([...B.map(x=>base(x)),base(v),base(v,e),sub(base(v,oth[0]),base(v,oth[1])),base(w)])));
    }
 }
 return result;
}
function allDistinct(B,O) {const pts=B.concat(O);return [0,1,2].every(e=>new Set(pts.map(x=>scalar(x,e))).size===pts.length);}
const B=[[1,1,5],[4,32,12],[42,23,16],[44,39,34]];
const O=[[41,19,22],[1,19,34],[26,10,33]];
const cases=Array.from({length:8},(_,j)=>caseDet(B,O,[0,1,2].filter(k=>((j>>k)&1)!==0)));
const poles=poleTests(B);
const expectc=[78,7,9,214,221,122,149,201], expectp=[138,105,53,216,101,174];
if(JSON.stringify(cases)!==JSON.stringify(expectc)||JSON.stringify(poles)!==JSON.stringify(expectp)||!allDistinct(B,O))throw Error("Certificate failed");
console.log(JSON.stringify({P,B,O,cases,poles}));
