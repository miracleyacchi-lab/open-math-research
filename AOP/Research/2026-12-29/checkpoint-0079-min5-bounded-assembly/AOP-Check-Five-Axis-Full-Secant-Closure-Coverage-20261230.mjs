'use strict';
// Exact scalar candidate/gate scan for a=5, 41<=b<2600, c>L and E>2b, at r=floor. Independent proof of signed gate hypotheses required; no pointwise Jacobian check or failure meaning.
// Node, no packages. All counts and products here are far below 2^53.
const assert={equal:(x,y)=>{if(x!==y)throw Error('bad exact balance');}};
const A=[0,1,2,3,4], list=f=>A.map(f);
function div(n,d) { // floor division with positive divisor
    if (!(d>0)) throw Error('nonpositive divisor');
    const r=n%d;
    return (n-r)/d - (r<0?1:0);
}
const ceil=(n,d)=>-div(-n,d);
function parameters(b,t) {
    const L=b+3, c=L+t, R=div(5*b*c,L+c), E=5*b-R;
    const sig=R*L-c*E, m=div(R,5), h=R%5;
    if (!h || R%b===0)
        return {old:true};
    const balanced=n=>list(i=>div((i+1)*n,5)-div(i*n,5));
    const sg=balanced(sig), M=balanced(h).map(x=>m+x);
    const K=list(i=>b-M[i]), d=list(i=>M[i]+M[(i+1)%5]-b);
    const n=d.map(x=>x+1), S=list(i=>M[i]*d[i]);
    const N=list(g=>R-M[g]-M[(g+4)%5]), ell=list(g=>c+N[g]-R);
    const X=list(g=>K[g]*ell[g]-N[g]+sg[g]);
    let v=0;
    const cs=list(i=>v+=S[i]-X[(i+2)%5]);
    assert.equal(v,0);
    const c0=Math.min(...cs), C=cs.map(x=>x-c0);
    return {b,t,c,R,E,sg,M,K,d,n,S,N,ell,C};
}
// Private middle columns plus at most one common column.
function regular(p,n,q,m,V,l) {
    const l1=Math.min(p,l),l2=Math.min(q,l);
    const b1=Math.max(p-Math.min(3,n-1),n);
    const b2=Math.max(q-Math.min(3,m-1),m);
    const k1=Math.min(b1,div(p*n,l1)),k2=Math.min(b2,div(q*m,l2));
    if (k1+k2>=V) {
        if (l1>=l2) return l1*Math.min(k1,V)+l2*Math.max(0,V-k1);
        return l2*Math.min(k2,V)+l1*Math.max(0,V-k2);
    }
    const u=k1<b1?p*n-l1*k1:0, v=k2<b2?q*m-l2*k2:0;
    return l1*k1+l2*k2+(k1+k2+1===V?Math.min(l,u+v):u+v);
}
function mixedAt(z,offset) {
    const {M,K,d,n,ell,N,C,sg}=z;
    const y=list(i=>C[i]+offset), r=list(i=>y[i]%d[i]);
    const q=list(i=>div(y[i],d[i])), p=list(i=>M[i]-(r[i]?1:0)-q[i]);
    const v=list(i=>p[i]-d[i]), w=list(i=>q[i]-d[i]);
    const Kmin=Math.min(...K);
    if (A.some(i=>v[i]<=0||w[i]<=0||p[i]>Kmin||q[i]>Kmin)) return false;
    for (const g of A) {
        const i=(g+3)%5, j=(g+2)%5, x=(g+1)%5, l=ell[g];
        const s=r[i]?n[i]-r[i]:0, u=r[j]?r[j]+1:0;
        if (l<=2 || s>K[g] || u>K[g]) return false;
        function deficit(V) {
            if (V<=0) return 0;
            const test=L=>regular(p[i],n[i],q[j],n[j],V,L);
            return Math.max(0,V*l-Math.min(test(l)+s+u,
                V+test(l-1)+Math.min(s,u),2*V+test(l-2)));
        }
        const groups=[[q[i],w[i]],[p[j],v[j]],[p[x],v[x]],[q[x],w[x]]];
        const nt=N[g]-p[i]-q[j]-(r[i]?1:0)-(r[j]?1:0);
        if (deficit(K[g])>nt-sg[g]) return false;
        // If every large group alone fills the projected deficit,
        // the optional exceptional singleton is free to add last.
        if (!deficit(K[g]-Math.min(...groups.map(h=>h[1])))) continue;
        if (r[x]) groups.push([1,1]);
        for (let mask=1;mask<(1<<groups.length);mask++) {
            let used=0, reserve=0;
            for (let h=0;h<groups.length;h++) if (mask&(1<<h)) {
                used+=groups[h][0]; reserve+=groups[h][1];
            }
            if (deficit(K[g]-reserve)>nt-used-sg[g]) return false;
        }
    }
    return true;
}
function mixed(z) {
    const {M,K,d,C,S,b}=z;
    const order=M.slice().sort((x,y)=>y-x);
    if (Math.min(...d)<1||2*(order[0]+order[1]-b)>Math.min(...K))
        return false;
    const lo=Math.max(...list(i=>d[i]*(d[i]+1)-C[i]));
    const hi=Math.min(...list(i=>d[i]*(M[i]-d[i]-1)-C[i]));
    if (lo>hi) return false;
    const centers=list(i=>S[i]-2*C[i]);
    const mid=div(Math.max(...centers)+Math.min(...centers),4);
    const center=Math.min(hi,Math.max(lo,mid));
    for (let j=0;j<=25;j++) for(const e of (j?[j,-j]:[0])) {
        const offset=center+e;
        if (offset>=lo && offset<=hi && mixedAt(z,offset)) return true;
    }
    return false;
}
function repeatedAt(z,offset) {
    const {M,K,d,n,ell,N,C,sg}=z;
    const y=list(i=>C[i]+offset),r=list(i=>y[i]%d[i]);
    const q=list(i=>div(y[i],d[i])),p=list(i=>M[i]-1-q[i]);
    if (A.some(i=>r[i]<=0||p[i]<=0)) return false;
    const k=Math.max(1,...list(g=>{
        const i=(g+3)%5;
        return K[g]-div(p[i]*n[i],ell[g]);
    }));
    if (A.some(i=>p[i]<2*d[i]+k)) return false;
    for(const g of A) {
        const i=(g+3)%5,j=(g+2)%5,l=ell[g];
        if(p[i]<K[g]+5 || p[i]-l<3*q[j]+1 || K[g]-k<=n[i]) return false;
        if(2*(p[i]+1+q[j])>5*(l-q[j]-1)) return false;
        const delta=N[g]-p[i]-q[j]-2-sg[g], loss=r[i]+q[j]*(n[i]-d[j]);
        if(delta-loss<k || l<q[j]+r[j]+2) return false;
    }
    return true;
}
function repeated(z) {
    if (Math.min(...z.d)<2||Math.min(...z.ell)<1) return false;
    for(let offset=0;offset<=6;offset++) if(repeatedAt(z,offset)) return true;
    return false;
}

function mid(b,c,r,E){
 const L=b+3,f=E-L,N=7,sg=r*(L+c)-5*b*c, C=3*r+N*b-sg;
 if(b<41||2*E<=3*b||E>2*b||c<=L||r-1<c||r-1>4*(b-1)||r<=E||E-b<15||E-b-5<10)return null;
 let n=0;
 for(let w=1;w<L;w++){
  const kk=Math.min(b,Math.floor(w*r/(r-N)));
  if((c-b)*(E-b)>=C){
   if(2*(b-kk)*b-(c-b)*(r-3*b)>=C)continue;
   if(c<3*b&&(3*b-c)*(E-b)*(b-kk)>=C*b)continue;
  }
  for(let g=1;g<=f;g++){
   const Z=w+g,H=E-Z;
   if((c-w)*H>(r-w)*(L-w)-1)continue;
   if(L*(c-w)*g<=f*(c-L)*w)continue;
   if(5*(L-w)*g*L+Math.max(0,L+c*E*w-c*L*Z)>L*Z*H)continue;
   n++;
   if(n>0)return false;
  }
 }
 return true;
}

function high(b,c,r,E){
 const L=b+3,f=E-L,d=f+3; if(c<=L||2*E>3*b||f<3||c<=E)return null;
 const ok=k=> (k*L-E)*f*(c-L)>=L*L*c && k*L*f>=E*E;
 if(f>=10&&2*d<=b&&b<2*d+6&&ok(6))return {kind:"MOV",k:6};
 if(f>=10&&b>=2*d+7&&2*b>=5*f+14&&ok(7))return {kind:"SC",k:7};
 for(let k=3;k<=b-2*d;k++){
  if(!ok(k))continue;
  const b0=b-k,t=[Math.floor(k/3),Math.floor((k+1)/3),Math.floor((k+2)/3)];
  const rr=t.map(x=>Math.max(0,d+x*f-b0));
  if(t.every((x,i)=>x*f<=b0&&2*rr[i]<=x*f)&&rr[1]+rr[2]<=2*d)return {kind:"TWO",k,t};
 }
 return false;
}

const fixedCutoffs={"3":1558,"4":371,"5":133,"6":180,"7":222,"8":274,"9":331,"10":393,"11":460,"12":532,"13":609,"14":691,"15":778,"16":870,"17":967,"18":1069,"19":1176,"20":1288,"21":1405,"22":1527,"23":1654,"24":1786,"25":1923};
const round=(b,c)=>Math.floor(5*b*c/(b+c+3));
const gates=(b,t)=>{const z=parameters(b,t);return z.old?0:mixed(z)?1:repeated(z)?2:3;};
const full46Input=[[5,41,64,121,84],[5,41,65,122,83],[5,42,65,124,86],[5,42,66,124,86],[5,43,67,127,88],[5,43,68,128,87],[5,44,70,131,89],[5,45,70,133,92],[5,45,71,134,91],[5,46,71,136,94],[5,46,72,136,94],[5,46,73,137,93],[5,47,73,139,96],[5,48,76,143,97],[5,49,77,146,99],[5,50,78,148,102],[5,50,79,149,101],[5,51,79,151,104],[5,52,80,154,106],[5,52,81,154,106],[5,54,85,161,109],[5,55,86,164,111],[5,56,86,166,114],[5,56,87,166,114],[5,57,88,169,116],[5,59,92,176,119],[5,60,94,179,121],[5,61,94,181,124],[5,62,95,184,126],[5,62,96,184,126],[5,64,100,191,129],[5,65,101,194,131],[5,66,101,196,134],[5,66,102,196,134],[5,67,103,199,136],[5,69,107,206,139],[5,70,109,209,141],[5,71,109,211,144],[5,72,110,214,146],[5,72,111,214,146],[5,74,115,221,149],[5,75,116,224,151],[5,76,117,226,154],[5,77,118,229,156],[5,80,124,239,161],[5,82,126,244,166]];
const skipFull146=process.argv.includes('--small-only');
const counts41=[0,0,0,0];const seam46=[];
if(!skipFull146){
 for(let b=41;b<2600;b++)for(let t=1;2*t<b+3;t++){
  const c=b+3+t,r=round(b,c),E=5*b-r,which=gates(b,t);
  if(E<=2*b)throw Error('the exact floor E bound failed');
  counts41[which]++;
  if(which===3&&t>2&&!(fixedCutoffs[t]&&b>=fixedCutoffs[t]))seam46.push([5,b,c,r,E]);
 }
 if(String(counts41)!=="331253,1349371,5071,5164")throw Error("E>2b bounded scan mismatch "+counts41);
 if(JSON.stringify(seam46)!==JSON.stringify(full46Input))throw Error("seam fixture roster mismatch");
} else seam46.push(...full46Input);
const bounded=[], byName={g49b:0,mixed:0,repeated:0,physical:0,fixed:0,midSmallExact:0,highSmallExact:0,uncovered:0};
for(let b=5;b<150;b++)for(let c=b+6;c<4*(b-1);c++){
 const t=c-b-3,r=round(b,c),E=5*b-r,f=E-b-3;
 if(b>=41&&E>2*b)continue; // assigned to the independently checked full-width arithmetic+46 route.
 if(fixedCutoffs[t]&&b>=fixedCutoffs[t]){byName.fixed++;continue;}
 if((f===1&&b>=28)||(f===2&&b>=80)){byName.physical++;continue;}
 let j=gates(b,t);if(j<3){byName[['g49b','mixed','repeated'][j]]++;continue;}
 const midResult=mid(b,c,r,E);
 if(midResult===true){byName.midSmallExact++;continue;}
 const highResult=high(b,c,r,E);
 if(highResult){byName.highSmallExact++;continue;}
 byName.uncovered++;bounded.push([5,b,c,r,E]);
}
if(byName.midSmallExact!==5373||byName.highSmallExact!==11841||bounded.length!==1677)throw Error("small exact scan mismatch");
const misses=new Set(bounded.map(z=>z[1]+":"+z[2])), first=new Map();
for(const z of bounded){const key=z[1]+":"+z[3];if(!first.has(key))first.set(key,z);}
const leastWidth=new Map(), frontier=[];
const dense=new Set([[14,20],[16,23],[17,24],[18,24],[18,26],[19,26],[19,27],[20,26],[20,27],[21,28],[22,28],[22,29],[23,30],[24,30],[24,31],[25,32],[26,32],[26,33],[27,34],[28,34],[28,35],[29,36],[30,36],[30,37],[31,38],[32,38],[32,39],[33,40],[34,41],[35,42],[37,44],[38,141],[39,46]].map(z=>z[0]+":"+z[1]));
for(let b=5;b<=149;b++)for(let c=b;c<4*(b-1);c++){
 const r=round(b,c), v=leastWidth.get(r), key=b+":"+c;
 if(misses.has(key)){
  const row=first.get(b+":"+r); if(row[2]!==c)continue; // same(b,r), use its minimum c.
  if(v===undefined||c<v){frontier.push({a:5,b,c,r,E:row[4],seed:17,mode:dense.has(key)?'dense':'chain'});leastWidth.set(r,c);}
 }else if(v===undefined||c<v)leastWidth.set(r,c); // a certified nonmiss may dominate later b,c.
}
if(first.size!==704||frontier.length!==701||frontier.filter(x=>x.mode==='dense').length!==33)throw Error("frontier mismatch");
const finalOut={full41scan:!skipFull146,counts41,byName,seam:seam46.map(([a,b,c,r,E])=>({a,b,c,r,E,seed:17,mode:"chain"})),frontier};
console.log(JSON.stringify(finalOut));
