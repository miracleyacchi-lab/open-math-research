
const fs=require('fs');
const asts=new Map(require('zlib').gunzipSync(fs.readFileSync(require('path').join(process.env.H3_RESTORE_WORKSPACE || require('path').resolve(__dirname,'..'),'h3-dot-fb-window','RawFBAstExact.jsonl.gz'))).toString('utf8').trim().split('\n').map(JSON.parse));
const U=null,TN=Symbol('Nat'),TB=Symbol('Bool'),TF=n=>({fin:n}),isN=x=>typeof x==='bigint',n2=(x,y,f)=>isN(x)&&isN(y)?f(x,y):U;
const sub=(x,y)=>x>=y?x-y:0n,div=(x,y)=>y===0n?0n:x/y,mod=(x,y)=>y===0n?x:x%y;
const a=(x,y)=>x===false?false:x===true?y():(y()===false?false:U);
const o=(x,y)=>x===true?true:x===false?y():(y()===true?true:U);
const not=x=>x===true?false:x===false?true:U;
const imp=(x,y)=>o(not(x),y);
const eq=(x,y)=>x===U||y===U?U:typeof x==='bigint'&&typeof y==='bigint'||typeof x==='boolean'&&typeof y==='boolean'?x===y:Array.isArray(x)&&Array.isArray(y)?eqarr(x,y):U;
function eqarr(x,y){if(x.length!==y.length)return false;let u=false;for(let i=0;i<x.length;i++){let v=eq(x[i],y[i]);if(v===false)return false;if(v===U)u=true;}return u?U:true}
function gcd(x,y){while(y){let t=x%y;x=y;y=t}return x}
const pow=(x,y)=>y>100000n?U:x**y;
const op={
'HAdd.hAdd':(x,y)=>n2(x,y,(x,y)=>x+y),'Nat.add':(x,y)=>n2(x,y,(x,y)=>x+y),
'HSub.hSub':(x,y)=>n2(x,y,sub),'Nat.sub':(x,y)=>n2(x,y,sub),
'HMul.hMul':(x,y)=>n2(x,y,(x,y)=>x*y),'Nat.mul':(x,y)=>n2(x,y,(x,y)=>x*y),
'HDiv.hDiv':(x,y)=>n2(x,y,div),'Nat.div':(x,y)=>n2(x,y,div),
'HMod.hMod':(x,y)=>n2(x,y,mod),'Nat.mod':(x,y)=>n2(x,y,mod),
'HPow.hPow':(x,y)=>n2(x,y,pow),'Nat.pow':(x,y)=>n2(x,y,pow),
'LE.le':(x,y)=>n2(x,y,(x,y)=>x<=y),'Nat.le':(x,y)=>n2(x,y,(x,y)=>x<=y),'Nat.ble':(x,y)=>n2(x,y,(x,y)=>x<=y),
'LT.lt':(x,y)=>n2(x,y,(x,y)=>x<y),'Nat.lt':(x,y)=>n2(x,y,(x,y)=>x<y),'Nat.blt':(x,y)=>n2(x,y,(x,y)=>x<y),
'Eq':eq,'Ne':(x,y)=>not(eq(x,y)),'Nat.beq':eq,'BEq.beq':eq,
'Min.min':(x,y)=>n2(x,y,(x,y)=>x<y?x:y),'Max.max':(x,y)=>n2(x,y,(x,y)=>x>y?x:y),'Nat.min':(x,y)=>n2(x,y,(x,y)=>x<y?x:y),'Nat.max':(x,y)=>n2(x,y,(x,y)=>x>y?x:y),
'Nat.gcd':(x,y)=>n2(x,y,gcd),'HAnd.hAnd':(x,y)=>n2(x,y,(x,y)=>x&y),'Nat.land':(x,y)=>n2(x,y,(x,y)=>x&y),'Nat.lor':(x,y)=>n2(x,y,(x,y)=>x|y),
'HShiftRight.hShiftRight':(x,y)=>n2(x,y,(x,y)=>x>>y),'HShiftLeft.hShiftLeft':(x,y)=>n2(x,y,(x,y)=>y>100000n?U:x<<y),
'Nat.shiftRight':(x,y)=>n2(x,y,(x,y)=>x>>y),'Nat.shiftLeft':(x,y)=>n2(x,y,(x,y)=>y>100000n?U:x<<y),
'Nat.testBit':(x,y)=>n2(x,y,(x,y)=>((x>>y)&1n)===1n)
};
const F=new Map(),failed=new Set(),quote=JSON.stringify;
function get(n){if(n==='Nat')return TN;if(n==='Bool')return TB;if(n==='Bool.true'||n==='True')return true;if(n==='Bool.false'||n==='False')return false;if(n==='RectangularH3.L')return x=>y=>n2(x,y,(x,y)=>sub(x+y,2n));if(n==='RectangularH3.expected')return x=>y=>z=>isN(x)&&isN(y)&&isN(z)&&x>0n&&y>0n&&z>0n?div(x*y*z+x+y+z-3n,x+y+z-2n):U;if(n==='RectangularH3.deficit')return x=>y=>z=>isN(x)&&isN(y)&&isN(z)&&x>0n&&y>0n&&z>0n?sub(x*y,div(x*y*z+x+y+z-3n,x+y+z-2n)):U;if(n==='RectangularH3.Backwards107.smallRankHigh0225')return x=>y=>r=>isN(x)&&isN(y)&&isN(r)?(A=>{let c=div(r*sub(x+y,2n),sub(x*y,r));return A<c?A:c;})(sub(sub(x,1n)*sub(y,1n),1n)):U;if(n==='RectangularH3.Upper')return x=>y=>n2(x,y,(x,y)=>sub(x,1n)*sub(y,1n));
 if(F.has(n))return F.get(n);if(!asts.has(n))return U;
 try{let expr=C(asts.get(n),[]),fn=new Function('get','ap','a','o','not','imp','eq','op','U','TN','TB','TF','forall','exists','ite','arr','fst','snd','proj','member','nth','natural','ofNat','unary','fin','listAll','listAny','range','cons','nil','tri','big', 'return '+expr);let v=fn(get,ap,a,o,not,imp,eq,op,U,TN,TB,TF,forall,exists,ite,arr,fst,snd,proj,member,nth,natural,ofNat,unary,fin,listAll,listAny,range,cons,nil,tri,BigInt);F.set(n,v);return v;}catch(e){failed.add(n);F.set(n,U);return U}
}
function ap(f,...args){try{for(let x of args){if(typeof f!=='function')return U;f=f(x)}return f}catch(e){return U}}
function ofNat(t,n){return t===TN&&isN(n)?n:U}
function natural(x){return isN(x)?x:U}
function unary(n,x){if(n==='Nat.succ')return isN(x)?x+1n:U;if(n==='Nat.pred')return isN(x)?sub(x,1n):U;if(n==='Nat.even')return isN(x)?x%2n===0n:U;if(n==='Nat.odd')return isN(x)?x%2n===1n:U;if(n==='Nat.decLe'||n==='Decidable.decide')return x===true||x===false?x:U;return U}
function fin(n,x){return isN(n)&&isN(x)&&n>0n?x%n:U}
function forall(t,f){if(t===true||t===false)return imp(t,()=>f(U));if(t===TB)return a(f(false),()=>f(true));if(t&&typeof t==='object'&&isN(t.fin)&&t.fin<=256n){let u=false;for(let i=0n;i<t.fin;i++){let v=f(i);if(v===false)return false;if(v!==true)u=true}return u?U:true;}let b=f(U);return b===true?true:t===U&&b===false?U:U}
function exists(t,f){if(t===true||t===false)return a(t,()=>f(U));if(t===TB)return o(f(false),()=>f(true));if(t&&typeof t==='object'&&isN(t.fin)&&t.fin<=256n){let u=false;for(let i=0n;i<t.fin;i++){let v=f(i);if(v===true)return true;if(v!==false)u=true}return u?U:false;}const v=f(U);return v===true&&t===TN?true:U}
function ite(cond,x,y){if(cond===true)return x();if(cond===false)return y();return U}
const arr=(...x)=>x,fst=x=>Array.isArray(x)?x[0]:U,snd=x=>Array.isArray(x)?x[1]:U,proj=(i,x)=>Array.isArray(x)?x[i]??U:U;
function member(x,y){if(!Array.isArray(y))return U;let u=false;for(let z of y){let v=eq(x,z);if(v===true)return true;if(v!==false)u=true;}return u?U:false}
function nth(l,i,d){return Array.isArray(l)&&isN(i)?l[Number(i)]??d:U}
function listAll(l,f){if(!Array.isArray(l)||typeof f!=='function')return U;let u=false;for(let x of l){let v=f(x);if(v===false)return false;if(v!==true)u=true}return u?U:true}
function listAny(l,f){if(!Array.isArray(l)||typeof f!=='function')return U;let u=false;for(let x of l){let v=f(x);if(v===true)return true;if(v!==false)u=true}return u?U:false}
const range=n=>isN(n)&&n<=10000n?Array.from({length:Number(n)},(_,i)=>BigInt(i)):U,cons=(x,xs)=>Array.isArray(xs)?[x,...xs]:U,nil=()=>[];
const tri=x=>x===true||x===false?x:U;
function C(e,env){if(!Array.isArray(e))return'U';let t=e[0];if(t==='b')return env[e[1]]||'U';if(t==='n')return 'BigInt('+quote(String(e[1]))+')';if(t==='c')return 'get('+quote(e[1])+')';if(t==='l'||t==='f'){let v='v'+env.length,body=C(e[3],[v,...env]);return t==='l'?'('+v+'=>'+body+')':'forall('+C(e[2],env)+','+v+'=>'+body+')'}if(t==='e'){let v='v'+env.length;return '(('+v+'=>'+C(e[4],[v,...env])+')('+C(e[3],env)+'))'}if(t==='p')return 'proj('+e[2]+','+C(e[3],env)+')';if(t!=='a')return'U';
 let fn=e[1],xs=e.slice(2),n=fn[0]==='c'?fn[1]:null;if(n){
 const last=i=>C(xs[xs.length-i],env),two=()=>last(2)+','+last(1),thunk=i=>'()=>'+last(i);
 if(op[n]){if(/^(HAdd|HSub|HMul|HDiv|HMod|HPow|HAnd|HShiftRight|HShiftLeft|LE|LT|Min|Max|CeilDiv)\./.test(n)&&!(xs[0]?.[0]==='c'&&xs[0][1]==='Nat'))return'U';return'op['+quote(n)+']('+two()+')';}
 if(n==='OfNat.ofNat')return'ofNat('+C(xs[0],env)+','+C(xs[1],env)+')';
 if(n==='And'||n==='Bool.and')return'a('+last(2)+','+thunk(1)+')';
 if(n==='Or'||n==='Bool.or')return'o('+last(2)+','+thunk(1)+')';
 if(n==='Not'||n==='Bool.not')return'not('+last(1)+')';
 if(n==='ite')return'ite('+C(xs[1],env)+','+thunk(2)+','+thunk(1)+')';
 if(n==='dite')return'ite('+C(xs[1],env)+',()=>ap('+last(2)+',U),()=>ap('+last(1)+',U))';
 if(n==='Decidable.decide')return'tri('+C(xs[0],env)+')';
 if(n==='Exists')return'exists('+last(2)+','+last(1)+')';
 if(n==='Fin')return'TF('+last(1)+')';
 if(n==='Fin.ofNat')return'fin('+C(xs[0],env)+','+last(1)+')';
 if(n==='Fin.val')return'natural('+last(1)+')';
 if(n==='Nat.succ'||n==='Nat.pred'||n==='Nat.even'||n==='Nat.odd')return'unary('+quote(n)+','+last(1)+')';
 if(n==='Prod.mk')return'arr('+two()+')';if(n==='Prod.fst')return'fst('+last(1)+')';if(n==='Prod.snd')return'snd('+last(1)+')';
 if(n==='List.cons')return'cons('+two()+')';if(n==='List.nil')return'nil()';if(n==='List.range')return'range('+last(1)+')';
 if(n==='Membership.mem')return'member('+last(1)+','+last(2)+')';
 if(n==='List.getD')return'nth('+last(3)+','+last(2)+','+last(1)+')';if(n==='List.all')return'listAll('+two()+')';if(n==='List.any')return'listAny('+two()+')';
 }
 return 'ap('+C(fn,env)+(xs.length?','+xs.map(x=>C(x,env)).join(','):'')+')';
}
function val(k,...args){return ap(get('RectangularH3.'+k),...args.map(BigInt))}
function result(v){let[a,b,c,r,e]=v;let tests={
 'unified':val('Unified93.fb',a,b,r),'W193':val('Backwards107.YearEnd.W193',a,b,c),
 'baseB':val('Batch64.boxB',a,b,r),'checked42':val('Checked42.sharedPay',a,b,c),
 'checked47':val('Checked47.paid',a,b,c),'checked48':val('Checked48.physical',a,b,c),
 'checked59':val('Checked59Root.paid',a,b,c),'flow66':val('Flow66.passes',a,b,c,r),
 'charge90':val('Charge90.passes',a,b,c,r)};
 // Positive-only bounded beta search: actual existence witness, unknown if none.
 tests.charge92=null;tests.charge101=null;
 for(let beta of [0,1,2,3,4,5,6,7,11]){
  if(tests.charge92!==true&&val('Cells92.Layout92.Gate92',beta,b,c,a,r)===true)tests.charge92=true;
  if(beta<=7&&tests.charge101!==true&&(val('Cells96.Layout96.Gate101',beta,b,c,a,r)===true||val('Cells96.Layout96.Cap102',beta,b,c,a,r)===true))tests.charge101=true;
  if(tests.charge92===true&&tests.charge101===true)break;
 }
 return tests;
}
if(require.main===module){let data=JSON.parse(require('zlib').gunzipSync(fs.readFileSync(require('path').join(process.env.H3_RESTORE_WORKSPACE || require('path').resolve(__dirname,'..'),'h3-dot-fb-window','CandidateR2.json.gz'))));let rows=[[25,25,125,452,173],[25,25,124,451,174],[27,27,154,545,184],...data.filter((x,i)=>i%973===0).slice(0,150)];let cnt={};let st=Date.now();for(let v of rows){let R=result(v);if(v[1]===v[0]&&v[0]<=27)console.log(v,R);for(let [k,x] of Object.entries(R)){let t=k+':'+String(x);cnt[t]=(cnt[t]||0)+1}}console.log({cnt,n:rows.length,ms:Date.now()-st,failed:[...failed]})}
module.exports={val,result};

