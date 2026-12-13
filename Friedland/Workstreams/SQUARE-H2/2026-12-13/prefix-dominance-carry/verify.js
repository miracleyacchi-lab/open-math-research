// Node.js; run with the pinned remaining.csv path as argument.
// No stored per-format witnesses or generated matrices.
const fs = require("node:fs");
const crypto = require("node:crypto");
const input = fs.readFileSync(process.argv[2]);
if (crypto.createHash("sha1").update(Buffer.from("blob "+input.length+"\0")).update(input).digest("hex") !== "72726eb6b696313c7ea241867bba60fda643c7ca") throw Error("wrong input blob");
function run(raw){
 function check(ok,msg){if(!ok)throw Error(msg)}
 const rows=raw.trim().split("\n").slice(1).map(l=>l.split(",").slice(0,2).map(Number));
 check(rows.length===312&&new Set(rows.map(x=>x.join(","))).size===312,"input");
 function cost(k,u,G,c,x,y,z){return (2*G-1)*c+2*c*u+x*(k-c+u-x)+y*(k-c+u-y)+y*x+y*(u-x)+(u-y)*x+z*(2*u-y-x-z)}
 function F(k,u,G,H,c){const n=k-c,t=Math.min(H-c,2*u);return (2*G-1)*c+2*c*u+(t<=2*n?t*(n+2*u)-Math.ceil(3*t*t/4):2*(n+u)*t-t*t-n*n)}
 function endpoint(k,u,G,H){return G===1?F(k,u,G,H,0):Math.max(F(k,u,G,H,Math.max(0,H-2*u)),F(k,u,G,H,Math.min(k,H)))}
 function brute(k,u,G,H){let best=0,count=0;for(let c=0;c<=Math.min(k,H);c++){if(G===1&&c)continue;for(let x=0;x<=Math.min(k-c,u,H-c);x++)for(let y=0;y<=Math.min(k-c,u,H-c-x);y++)for(let z=0;z<=Math.min(u-x,u-y,H-c-x-y);z++){count++;best=Math.max(best,cost(k,u,G,c,x,y,z))}}return [best,count]}
 function budget(m,J){return Math.max(J*(2*m-J)+4,J*(2*(m-1)-J)+2*(m-1))}
 function head(m,r,k,B,G){const J=2*G,r0=r-B;return m<=k&&2*k<=3*m-2&&k<=r0&&B<=m&&(B===0||(J<m&&r0>=3*m+2&&(J*(2*m-J)<=r0||budget(m,J)<=2*(r0-m)||(r0>=4*m-4&&budget(m,J)<=3*(r0-m)))))}
 function pair(m,r,k,B,Gin,Gout){const u=m-k,E=r-B-k,H=Math.max(1,2*Gout-2);return 0<=k&&k<=m&&B<=m&&E>=0&&H<=m&&(u+Gin)**2-Gin<=E&&(H*(2*m-H)<=r-B||endpoint(k,u,Gin,H)<=E)}
 function solve(a,m,onlyFixed){
  const L=2*m-2,D=a+L,r=Math.floor((a*m*m+D-1)/D),v=m*m-r,sigma=r*D-a*m*m,eps=a*v%2,s=Math.floor(a/2),bs=[0,...Array.from({length:s},(_,i)=>2*(i+1)+a%2)];
  check(Number.isSafeInteger(a*m*m+D)&&0<=sigma&&sigma<2*L&&sigma%2===eps,"rounding");
  const pack=Array.from({length:7},()=>[{B:0,g:0}]);
  for(let G=2;G<=6;G++)for(let t=1;t<=L/2;t++){let best={B:Infinity,g:0};for(let g=2;g<=G;g++){const h=g*(g-1)/2;if(h<=t&&g+pack[G][t-h].B<best.B)best={B:g+pack[G][t-h].B,g}}pack[G][t]=best}
  let states=[{N:0,c:0,S:0,B:0,G:1,prev:null}],trials=0,peak=1;
  for(let i=1;i<=s;i++){
   const next=[],buckets=new Map();let p=0;
   // states already sorted by c, since produced by the increasing c loop.
   for(let c=i===s?sigma:eps;c<=(i===s?sigma:onlyFixed?eps:sigma);c+=2){
    while(p<states.length&&states[p].c<=c){const x=states[p++],key=x.N+","+x.G,y=buckets.get(key);if(!y||x.B<y.B)buckets.set(key,x)}
    const n=Math.floor((bs[i]*v+c)/L);
    for(const N of i===s?[r]:[n,...((bs[i]*v+c)%L===0?[n-1]:[])]){
     const S=bs[i]*v+c-N*L;if(S<0||S>L||S%2)continue;
     for(const G of S===0?[1]:[2,3,4,5,6]){
      const B=pack[G][S/2].B;if(B>m)continue;
      for(const x of buckets.values()){
       trials++;const k=N-x.N;if(k<x.B)continue;
       if(i===1&&a%2?head(m,r,k,B,G):pair(m,r,k,B,x.G,G)){
        next.push({N,c,S,B,G,prev:x});break
       }
      }
     }
    }
   }
   states=next;peak=Math.max(peak,states.length);if(!states.length)return {ok:false,trials,peak};
  }
  let path=[];for(let p=states[0];p;p=p.prev)path.push(p);path.reverse();
  check(path.length===s+1&&path[s].N===r&&path[s].S===0,"terminal");
  let tuples=0,pairs=0,heads=0,groups=0;
  for(let i=0;i<s;i++){
   const x=path[i],y=path[i+1],k=y.N-x.N,u=m-k,H=Math.max(1,2*y.G-2),E=r-y.B-k;
   check(x.c<=y.c&&x.S+(bs[i+1]-bs[i])*v<=k*L+y.S,"carry");
   let t=x.S/2,sz=0,carry=0;
   while(t){const g=pack[x.G][t].g;check(2<=g&&g<=x.G,"group");sz+=g;carry+=g*(g-1);t-=g*(g-1)/2;groups++}
   check(sz===x.B&&carry===x.S&&sz<=k,"actual packing");
   if(i===0&&a%2){check(head(m,r,k,y.B,y.G),"head gate");heads++}
   else{check(pair(m,r,k,y.B,x.G,y.G),"pair gate");const [q,n]=brute(k,u,x.G,H);check(q===endpoint(k,u,x.G,H),"endpoint mismatch");check(H*(2*m-H)<=r-y.B||q<=E,"original rank gate");tuples+=n;pairs++}
  }
  return {ok:true,trials,peak,tuples,pairs,heads,groups};
 }
 let total={formats:rows.length,fixed:0,variable:0,fail:[],trials:0,peak:0,tuples:0,pairs:0,heads:0,groups:0,even:0,odd:0};
 for(const [a,m] of rows){let q=solve(a,m,true);total.trials+=q.trials;total.peak=Math.max(total.peak,q.peak);
 if(q.ok)total.fixed++;else{q=solve(a,m,false);total.trials+=q.trials;total.peak=Math.max(total.peak,q.peak);if(q.ok)total.variable++;else{total.fail.push([a,m]);continue}}
 for(const key of ["tuples","pairs","heads","groups"])total[key]+=q[key];total[a%2?"odd":"even"]++}
 check(total.fail.length===0,"uncovered formats");
 return total;
}
console.log(JSON.stringify(run(input.toString("utf8")),null,2));
