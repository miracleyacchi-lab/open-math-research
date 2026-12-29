'use strict';
// Exact scalar candidate/gate scan for a=5, 41<=b<2600, c>L and E>2b, at r=floor. Independent proof of signed gate hypotheses required; no pointwise Jacobian check or failure meaning.
// Node, no packages. All counts and products here are far below 2^53.
const assert=require('node:assert/strict');
const fs=require('node:fs');
const A=[0,1,2,3,4], list=f=>A.map(f);
function div(n,d) { // floor division with positive divisor
    if (!(d>0)) throw Error('nonpositive divisor');
    const r=n%d;
    return (n-r)/d - (r<0?1:0);
}
const ceil=(n,d)=>-div(-n,d);
function parameters(b,t) {
    const L=b+3, c=L+t, R=div(5*b*c,L+c), E=5*b-R;
    if (E<=2*b) return null;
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
const counts=[0,0,0,0], residual=new Map(), uncovered=[];
for(let b=41;b<2600;b++) for(let t=1;2*t<b+3;t++) {
    const z=parameters(b,t);
    if (!z) continue;
    if (z.old) counts[0]++;
    else if (mixed(z)) counts[1]++;
    else if (repeated(z)) counts[2]++;
    else { counts[3]++; const row=[5,b,z.c,z.R,z.E]; uncovered.push(row); if (!residual.has(b+':'+z.R)) residual.set(b+':'+z.R,row); }
}

assert.deepEqual(counts,[331253,1349371,5071,5164]);
assert.equal(residual.size,5157);
const tsv=rows=>'a\tb\tc\tr_floor\tE\n'+rows.map(r=>r.join('\t')).join('\n')+'\n';
fs.writeFileSync('AOP-Five-Signed-Gates-Uncovered.tsv',tsv(uncovered),'utf8');
fs.writeFileSync('AOP-Five-Signed-Gates-Minimal-c-by-b-r.tsv',tsv([...residual.values()]),'utf8');
console.log(JSON.stringify({counts,labels:['divisible_G49B','mixed','repeated','uncovered'],min_c_groups:residual.size,restricted_total:counts.reduce((a,b)=>a+b,0)},null,2));
