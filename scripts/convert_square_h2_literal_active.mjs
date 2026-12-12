// Exact retained literal reduced witnesses. Run with node from a checkout.
// Prints generated candidate sources to a new directory; does not modify tracked files.
import fs from 'node:fs';
import path from 'node:path';
const P="ResearchVerification/Friedland/SquareH2/",N="ResearchVerification.Friedland.SquareH2.";
const range=n=>Array.from({length:n},(_,i)=>i),mod=x=>(x%1009+1009)%1009,arr=x=>"#["+Array.from(x).join(",")+"]";
function rng(seed){const T=1n<<32n,U=1n<<64n,W=1n<<128n,M=47026247687942121848144207491837523525n;let h=0x43b0d7e5n,p=[];function hash(v){let x=v^h;h=h*0x931e8875n%T;x=x*h%T;return x^(x/65536n)}function mix(x,y){let z=(0xca01f9ddn*x%T+T-0x4973f715n*y%T)%T;return z^(z/65536n)}for(let i=0;i<4;i++)p.push(hash(i===0?BigInt(seed)%T:0n));for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j)p[j]=mix(p[j],hash(p[i]));h=0x8b51f9ddn;let a=[];for(let i=0;i<8;i++){let x=p[i%4]^h;h=h*0x58f38dedn%T;let v=x*h%T;a.push(v^(v/65536n))}let w=range(4).map(i=>a[2*i]+T*a[2*i+1]),inc=(2n*(w[2]*U+w[3])+1n)%W,state=((inc+w[0]*U+w[1])*M+inc)%W,cache=null;function raw(){if(cache!==null){let x=cache;cache=null;return x}state=(state*M+inc)%W;let u=((state/U)^state)%U,rot=state/(1n<<122n),y=rot===0n?u:(u/(1n<<rot)+u*(1n<<(64n-rot)))%U;cache=y/T;return y%T}function bounded(n){let b=BigInt(n);for(let k=0;k<64;k++){let z=raw()*b;if(z%T>=(T-b)%b)return Number(z/T)}return 0}return {choice(k){let a=[];for(let j=0;j<k;j++){let i=996-k+j,v=bounded(i+1);a.push(a.includes(v)?i:v)}for(let j=0;j<k-1;j++){let i=k-1-j,v=bounded(i+1);[a[i],a[v]]=[a[v],a[i]]}return a.map(x=>x+1)},draw:n=>range(n).map(()=>bounded(996)+1)}}
const mul=Array.from({length:1009},(_,i)=>Uint16Array.from(range(1009),j=>i*j%1009)),iv=new Uint16Array(1009);iv[1]=1;for(let k=2;k<1009;k++)iv[k]=mod(-Math.floor(1009/k)*iv[1009%k]);
function eliminate(B,order,n,full){let pivots=[];for(let i=0;i<n;i++){let p=i;while(p<B.length&&!B[p][i])p++;if(p===B.length)throw Error("singular at "+i+"/"+n);[B[i],B[p]]=[B[p],B[i]];if(order)[order[i],order[p]]=[order[p],order[i]];let row=B[i],pivot=row[i],v=mul[iv[pivot]];pivots.push(pivot);for(let j=i;j<row.length;j++)row[j]=v[row[j]];for(let k=full?0:i+1;k<B.length;k++){if(k===i)continue;let a=B[k];if(a[i]){let v=mul[a[i]];for(let j=i;j<a.length;j++){let x=a[j]-v[row[j]];a[j]=x<0?x+1009:x}}}}return pivots}
function extend(flat,own,m){let basis=[],echelon=[],pivots=[],candidates=[...own.map(t=>flat.slice(t*m,(t+1)*m)),...range(m).map(i=>range(m).map(j=>+(i===j)))];for(let k=0;k<candidates.length&&basis.length<m;k++){let v=candidates[k],u=Array.from(v);for(let i=0;i<echelon.length;i++){let z=u[pivots[i]],row=echelon[i];if(z)for(let j=0;j<m;j++)u[j]=mod(u[j]-z*row[j])}let q=u.findIndex(x=>x!==0);if(q<0){if(k<own.length)throw Error("dependent own");continue}basis.push(v);pivots.push(q);echelon.push(u.map(x=>x*iv[u[q]]%1009))}if(basis.length!==m)throw Error("basis");const B=basis.map((row,i)=>Uint16Array.from([...row,...range(m).map(j=>+(i===j))]));eliminate(B,null,m,true);const V=B.map(x=>x.slice(m));for(let i=0;i<m;i++)for(let j=0;j<m;j++){let z=0;for(let k=0;k<m;k++)z+=basis[i][k]*V[k][j];if(z%1009!==+(i===j))throw Error("basis inverse")};let out=Array(flat.length).fill(0);for(let t=0;t<flat.length/m;t++)for(let j=0;j<m;j++){let sum=0;for(let k=0;k<m;k++)sum+=flat[t*m+k]*V[k][j];out[t*m+j]=sum%1009}return out}
const pack=row=>{let x=0n;for(let j=row.length-1;j>=0;j--)x=x*1009n+BigInt(row[j]);return x.toString()};
function parsePlan(s){const num=k=>Number(s.match(new RegExp("\\b"+k+" := (\\d+)"))[1]),pa=k=>JSON.parse(s.match(new RegExp("\\b"+k+" := ([^\\n}]+)"))[1].trim().replaceAll("#",""));return {a:num("a"),m:num("m"),r:num("r"),ks:pa("ks"),out:pa("outgoing"),swaps:pa("swaps")}}
function derive(p){const {a,m,r,ks,out,swaps}=p,nb=a/2;if(ks.length!==nb||swaps.length||r!==Math.ceil(a*m*m/(a+2*m-2))||ks.reduce((x,y)=>x+y,0)!==r)throw Error("plan mismatch");const starts=ks.map((_,i)=>ks.slice(0,i).reduce((s,x)=>s+x,0)),gs=i=>{let q=out[i-1]??[];return [...q,...Array(ks[i]-q.reduce((s,x)=>s+x,0)).fill(1)]};const L={owners:[],groups:[],scales:[]};for(let i=0;i<nb;i++)for(let g of gs(i)){let t=L.groups.length;for(let j=0;j<g;j++){L.owners.push(i);L.groups.push(t);L.scales.push(j)}}const g=rng(2026120911+a*100003+m),rawY=g.draw(r*m),rawZ=g.draw(r*m),blocks=[];
for(let b=0;b<nb;b++){let og=gs(b),ts=g.choice(og.length),w=g.draw(2*out[b].length),rx=Array(2*r).fill(0),sx=Array(2*r).fill(0),slopes=[],t=starts[b];for(let j=0;j<og.length;j++){rx[2*t]=1;rx[2*t+1]=ts[j];slopes.push(...Array(og[j]).fill(ts[j]));t+=og[j]}t=starts[b+1];for(let j=0;j<out[b].length;j++){sx[2*t]=w[2*j];sx[2*t+1]=w[2*j+1];t+=out[b][j]}const k=ks[b],own=range(k).map(j=>starts[b]+j),yy=extend(rawY,own,m),zz=extend(rawZ,own,m),coords=[];for(let j=0;j<m;j++)for(let l=0;l<m;l++){let q=j*m+l;if(j<k&&l<k&&(j===l||slopes[j]!==slopes[l]))continue;if(j<k||l<k)coords.push(m*m+q);else coords.push(q,m*m+q)}const n=coords.length,rev=Array(2*m*m).fill(0);coords.forEach((q,j)=>rev[q]=j);let act=[];for(let u=0;u<2;u++)for(let j=0;j<m;j++)for(let l=0;l<m;l++)if((!(j<k&&l<k)||(j!==l&&slopes[j]===slopes[l]))&&(!(j<k||l<k)||u===1))act.push(u*m*m+j*m+l);if(JSON.stringify([...coords].sort((x,y)=>x-y))!==JSON.stringify(act)||new Set(coords).size!==n)throw Error("coverage");const x=(t,u)=>L.owners[t]===b?rx[2*L.groups[t]+u]:L.owners[t]===b+1?L.scales[t]*sx[2*L.groups[t]+u]:0;for(let j=0;j<k;j++){if(x(own[j],0)!==1||L.owners[own[j]]!==b)throw Error("x norm");for(let l=0;l<m;l++)if(yy[own[j]*m+l]!==+(j===l)||zz[own[j]*m+l]!==+(j===l))throw Error("yz norm")}const width=2+2*m,cols=[];for(let t=0;t<r;t++)if(L.owners[t]!==b)cols.push(t*width,t*width+1);let start=starts[b+1];for(let sz of out[b]){for(let i=0;i<sz;i++)for(let j=0;j<sz;j++)if(i!==j)cols.push(r*width+(start+i)*r+start+j);start+=sz}function entry(c,u,j,l){if(c<r*width){let t=Math.floor(c/width),v=c%width;if(v<2)return v===u?yy[t*m+j]*zz[t*m+l]:0;if(v<2+m)return L.owners[t]===b&&v-2===j?x(t,u)*zz[t*m+l]:0;return L.owners[t]===b&&v-2-m===l?x(t,u)*yy[t*m+j]:0}let t=Math.floor((c-r*width)/r),v=(c-r*width)%r;return L.owners[t]===b+1&&L.owners[v]===b+1&&L.groups[t]===L.groups[v]?(x(t,u)-x(v,u))*yy[v*m+j]*zz[t*m+l]:0}const row=c=>Uint16Array.from(coords,q=>{let u=Math.floor(q/(m*m)),j=Math.floor(q/m)%m,l=q%m;return mod(entry(c,u,j,l)-((j<k||l<k)?slopes[j<k?j:l]*entry(c,0,j,l):0))});let order=cols.slice();eliminate(cols.map(row),order,n,false);const selected=order.slice(0,n),piv=eliminate(selected.map(row),null,n,false);if(piv.length!==n||piv.some(v=>!v))throw Error("rank");const yc=range(r).map(t=>pack(yy.slice(t*m,(t+1)*m))),zc=range(r).map(t=>pack(zz.slice(t*m,(t+1)*m)));for(let j=0;j<k;j++)if(BigInt(yc[own[j]])!==1009n**BigInt(j)||BigInt(zc[own[j]])!==1009n**BigInt(j))throw Error("packed own");blocks.push({b,k,n,rx,sx,own,coords,selected,rev,yc,zc,slopes:range(m).map(j=>x(own[j]??0,1)),pivotProduct:piv.reduce((s,v)=>s*v%1009,1)});}
return {L,blocks}}
function render(p,name,L,blocks){
 const {a,m,r}=p,nb=a/2,ns=N+name,layoutName=name+"CompactLayout",files=[],adds=[];
 files.push({path:P+layoutName+".lean",content:`import ${ns}Input
import ${N}ReducedCompactFactors

namespace ${ns}
open EvenSeededReduced EvenLiteralCertificate
def compactLayout : Layout := ⟨${arr(L.owners)},${arr(L.groups)},${arr(L.scales)}⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout_eq : layout plan=compactLayout := by
  have h₁ : (layout plan).owners=compactLayout.owners := by decide +kernel
  have h₂ : (layout plan).groups=compactLayout.groups := by decide +kernel
  have h₃ : (layout plan).scales=compactLayout.scales := by decide +kernel
  generalize ha : layout plan=L at h₁ h₂ h₃ ⊢
  generalize hb : compactLayout=R at h₁ h₂ h₃ ⊢
  cases L
  cases R
  simp_all

#print axioms layout_eq
end ${ns}
`});adds.push("import "+N+layoutName);
 for(const D of blocks){const {b,k,n}=D,shapeName=name+"Shape"+b;
 files.push({path:P+shapeName+".lean",content:`import ${N}${layoutName}
import ${N}ReducedCoverInverse

namespace ${ns}
open EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors
def yRows${b} : Array ℕ := #[
${D.yc.join(",\n")}
]
def zRows${b} : Array ℕ := #[
${D.zc.join(",\n")}
]
def Y${b} : Fin ${r} → Fin ${m} → ℤ := packedFactor yRows${b}
def Z${b} : Fin ${r} → Fin ${m} → ℤ := packedFactor zRows${b}
def shapeData${b} : ReducedData :=
  ⟨⟨${arr(D.rx)},${arr(D.sx)},#[],#[],${arr(D.selected)},${arr(range(n))}⟩,
    ${arr(D.own)},${arr(D.coords)}⟩
def reduced${b} : ReducedData := withFactors shapeData${b} Y${b} Z${b}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ownRows${b} (j : Fin ${m}) :
    j.val < shapeData${b}.own.size →
      owner compactLayout (ownAt shapeData${b} (by decide : 0 < ${r}) j) = ${b} ∧
      xInt compactLayout shapeData${b}.factors ${b} (ownAt shapeData${b} (by decide : 0 < ${r}) j) 0 = 1 ∧
      yRows${b}[(ownAt shapeData${b} (by decide : 0 < ${r}) j).val]?.getD 0 = 1009^j.val ∧
      zRows${b}[(ownAt shapeData${b} (by decide : 0 < ${r}) j).val]?.getD 0 = 1009^j.val := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem unitDigits${b} (j : Fin ${m}) :
    ∀ l : Fin ${m}, (((1009^j.val / 1009^l.val) % 1009 : ℕ) : ℤ) =
      (if l=j then 1 else 0) := by
  fin_cases j <;> decide +kernel

theorem normalized${b} : normalized (layout plan) reduced${b} ${b} ${r} ${m} (by decide) := by
  rw [layout_eq]
  apply (normalized_iff compactLayout shapeData${b} ${b} (by decide : 0 < ${r}) Y${b} Z${b}).mpr
  intro j hj
  obtain ⟨ho,hx,hy,hz⟩ := ownRows${b} j hj
  refine ⟨ho,hx,?_⟩
  intro l
  constructor
  · unfold Y${b} packedFactor
    rw [hy]
    exact unitDigits${b} j l
  · unfold Z${b} packedFactor
    rw [hz]
    exact unitDigits${b} j l

private def slopes${b} : Fin ${m} → ℤ := fun j =>
  (${arr(D.slopes)} : Array ℤ)[j.val]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slopes_eq${b} : slope compactLayout shapeData${b} ${b} (by decide : 0 < ${r}) = slopes${b} := by
  funext j
  fin_cases j <;> decide +kernel

private def reverse${b} : Array ℕ := ${arr(D.rev)}
private def inv${b} (q : Row ${m}) : Fin ${n} :=
  ⟨(reverse${b}[(rowCode ${m} q).val]?.getD 0) % ${n},Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers${b} : covers (r:=${r}) (m:=${m}) (layout plan) reduced${b} ${b} (by decide) (by decide) := by
  rw [layout_eq]
  apply (covers_iff compactLayout shapeData${b} ${b}
    (by decide : 0 < ${r}) (by decide : 0 < ${m}) Y${b} Z${b}).mpr
  apply ReducedCoverInverse.covers_of_inverse compactLayout shapeData${b} ${b} (by decide) (by decide) inv${b}
  · rw [slopes_eq${b}]
    change ∀ j : Fin ${n}, active ${k} slopes${b} (coordAt shapeData${b} (by decide : 0 < ${m}) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin ${n}, inv${b} (coordAt shapeData${b} (by decide : 0 < ${m}) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · rw [slopes_eq${b}]
    intro q
    rcases q with ⟨u,j,l⟩
    revert l
    fin_cases u <;> fin_cases j <;> decide +kernel

#print axioms normalized${b}
#print axioms covers${b}
end ${ns}
`},{path:P+name+"Rank"+b+".lean",content:`import ${N}${shapeName}
import ${N}PackedUnitReplayTactic1009

namespace ${ns}
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit${b} : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced${b} ${b} (by decide : 0 < ${r}) (by decide : 0 < ${m})).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced${b}
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData${b} ${b}
    (by decide : 0 < ${r}) (by decide : 0 < ${m}) Y${b} Z${b}]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData${b} ${b}
    (by decide : 0 < ${r}) (by decide : 0 < ${m}) Y${b} Z${b}) dim ${n}

#print axioms unit${b}
end ${ns}
`});adds.push("import "+N+shapeName)}
 files.push({path:P+name+".lean",content:range(nb).map(b=>`import ${ns}Rank${b}`).join("\n")+`
import ${N}EvenReducedUnits

namespace ${ns}
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate
def compactData (i : Fin ${nb}) : ReducedData :=
  (![${range(nb).map(b=>"reduced"+b).join(",")}] : Fin ${nb} → ReducedData) i

theorem square_${m} : BoundedSquare ${a} ${m} := by
  apply EvenReducedUnits.bounded_of_units ${nb} ${m} ${r}
    (by decide) (by decide) (by decide) (layout plan) compactData
  · intro i
    fin_cases i
${range(nb).map(b=>`    · exact normalized${b}`).join("\n")}
  · intro i
    fin_cases i
${range(nb).map(b=>`    · exact covers${b}`).join("\n")}
  · intro i
    fin_cases i
${range(nb).map(b=>`    · exact unit${b}`).join("\n")}

#print axioms square_${m}
end ${ns}
`});return {files,adds}}
export {render,eliminate};
import {pathToFileURL} from "node:url";
function main(){
const [name,dest]=process.argv.slice(2);if(!/^EvenLiteralSeeded\d+_\d+$/.test(name??"")||!dest)throw Error("usage: node scripts/convert_square_h2_literal_active.mjs CASE NEW_OUTPUT_DIR");
if(fs.existsSync(dest))throw Error("output exists");const p=parsePlan(fs.readFileSync(P+name+"Input.lean","utf8")),{L,blocks}=derive(p),o=render(p,name,L,blocks);
for(const f of o.files){const target=path.join(dest,f.path);fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,f.content,{flag:"wx"})}
fs.writeFileSync(path.join(dest,"imports.txt"),o.adds.join("\n")+"\n");
console.log(JSON.stringify({case:name,blocks:blocks.map(b=>({b:b.b,n:b.n,pivotProduct:b.pivotProduct})),status:"external_exact_rank_only"},null,2));
}
if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) main();
