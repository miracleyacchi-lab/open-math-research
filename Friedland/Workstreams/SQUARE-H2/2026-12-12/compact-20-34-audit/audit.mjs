// Independent external check of the literal reduced 20 x 34 x 34 witnesses.
// Run from a checkout of the recorded source revision: node <this file> [repo root].
// This is not a Lean oracle. No matrix payloads are written.
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
const root=join(process.argv[2]??'.','ResearchVerification/Friedland/SquareH2');
const prefix='EvenLiteralSeeded20_34',p=1009,m=34,r=269;
const shas=['5f4162a9d4655a3425c1e5192d5b55af3bd63aff','839c15228b2ac707a91f202395a8e64258a90e4a','54111914694a0c7236aadfe06339b2a342383032','e7e5879dc0f2957b147396802e8df457ea5730d1','9ad265ba8a9c2029fbb3317e5305cf3d2b1a086a','278dc4457414d292daad6d8acb46f589b95bd803','2e46abb13948312e675480d2102896e0a62564a6','8ae02f8784d2074715a41bdf314fd5e26609b3e3','53c416e03b4471de378c859a36361dc5fb4e8070','ea196c9838af21cddac706e2687b91e59d789fd3'];
const expected=[895,955,704,785,121,313,565,307,362,781];
const get=(suffix,sha)=>{const b=readFileSync(join(root,prefix+suffix+'.lean'));assert.equal(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex'),sha);return b.toString('utf8')};
const arr=s=>[...s.matchAll(/#\[\s*([\d,\s-]*)\]/g)].map(a=>a[1].trim()?a[1].split(',').map(x=>BigInt(x.trim())):[]);
const [owners,groups,scales]=arr(get('CompactLayout','bcf9cf23a8e4baa504bf31d15db8592e8a302e13')).slice(0,3).map(a=>a.map(Number));
assert.equal(owners.length,r);assert.equal(groups.length,r);assert.equal(scales.length,r);
const mod=x=>((x%p)+p)%p;
const inv=new Int32Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=mod(-Math.floor(p/i)*inv[p%i]);
for(let b=0;b<10;b++){
 const s=get('Shape'+b,shas[b]);
 const [ys,zs]=arr(s.slice(0,s.indexOf('def shapeData')));
 const [rx,sx,emptyY,emptyZ,cols,pivots,own,coords]=arr(s.slice(s.indexOf('def shapeData'),s.indexOf('def reduced')));
 assert.equal(emptyY.length,0);assert.equal(emptyZ.length,0);
 const [RX,SX,C,O,Q]=[rx,sx,cols,own,coords].map(a=>a.map(Number));
 const decode=a=>a.map(x=>{const out=Array.from({length:m},()=>{const z=Number(x%1009n);x/=1009n;return z});assert.equal(x,0n);return out});
 const Y=decode(ys),Z=decode(zs);
 assert.equal(Y.length,r);assert.equal(Z.length,r);assert.equal(Q.length,C.length);
 assert.ok(C.every(c=>c>=0&&c<r*(2+2*m)+r*r));assert.ok(Q.every(q=>q>=0&&q<2*m*m));assert.ok(O.every(t=>t>=0&&t<r));
 const x=(t,i)=>owners[t]===b?RX[2*groups[t]+i]:owners[t]===b+1?scales[t]*SX[2*groups[t]+i]:0;
 const slopes=O.map(t=>x(t,1));
 let normal=0;for(let j=0;j<O.length;j++){const t=O[j];assert.equal(owners[t],b);assert.equal(x(t,0),1);for(let l=0;l<m;l++){assert.equal(Y[t][l],+(j===l));assert.equal(Z[t][l],+(j===l));normal+=2}}
 const active=[];for(let a=0;a<2;a++)for(let j=0;j<m;j++)for(let l=0;l<m;l++){const jj=j<O.length,ll=l<O.length;if((!(jj&&ll)||(j!==l&&slopes[j]===slopes[l]))&&(!(jj||ll)||a===1))active.push(a*m*m+j*m+l)}
 assert.equal(new Set(Q).size,Q.length);assert.equal(active.length,Q.length);assert.ok(active.every(q=>Q.includes(q)));
 const entry=(a,j,l,c)=>{if(c<r*(2+2*m)){const t=Math.floor(c/(2+2*m)),u=c%(2+2*m);if(u<2)return u===a?Y[t][j]*Z[t][l]:0;if(u<2+m)return owners[t]===b&&u-2===j?x(t,a)*Z[t][l]:0;return owners[t]===b&&u-2-m===l?x(t,a)*Y[t][j]:0}const v=c-r*(2+2*m),t=Math.floor(v/r),u=v%r;return owners[t]===b+1&&owners[u]===b+1&&groups[t]===groups[u]?(x(t,a)-x(u,a))*Y[u][j]*Z[t][l]:0};
 const A=C.map(c=>Int32Array.from(Q,q=>{const a=Math.floor(q/(m*m)),j=Math.floor(q/m)%m,l=q%m;const v=entry(a,j,l,c)-(j<O.length||l<O.length?(j<O.length?slopes[j]:slopes[l])*entry(0,j,l,c):0);assert.ok(Number.isSafeInteger(v));return mod(v)}));
 const n=A.length;let det=1,rank=0;for(let k=0;k<n;k++){let i=k;while(i<n&&A[i][k]===0)i++;if(i===n){det=0;break}if(i!==k){[A[k],A[i]]=[A[i],A[k]];det=mod(-det)}let row=A[k],v=row[k];det=mod(det*v);rank++;for(let i=k+1;i<n;i++){let w=A[i];if(!w[k])continue;let a=mod(w[k]*inv[v]);w[k]=0;for(let j=k+1;j<n;j++)w[j]=mod(w[j]-a*row[j]);}}
 assert.equal(rank,n);assert.equal(det,expected[b]);console.log(JSON.stringify({b,n,normal,rank,det}));
}
