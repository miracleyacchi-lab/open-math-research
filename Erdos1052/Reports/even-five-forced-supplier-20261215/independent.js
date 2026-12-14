// Independent exact replay: trial division, full descendant sets, upward path scan.
const B=100000;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function f(a,b=1){a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return [a/g,b/g]}
const add=(x,y)=>f(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const sub=(x,y)=>f(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
const mul=(x,y)=>f(x[0]*y[0],x[1]*y[1]);
const div=(x,y)=>f(x[0]*y[1],x[1]*y[0]);
const gt=(x,y)=>x[0]*y[1]>y[0]*x[1];
const one=f(1),two=f(2),scale=1000000000n;
const up=x=>String((x[0]*scale+x[1]-1n)/x[1]);
function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
let primes=[];for(let p=3;p<=B;p+=2)if(p!==5&&prime(p))primes.push(p);
let C=new Map();for(let p of primes){let x=p+1,a=[];for(let q of [2,5])while(x%q===0)x/=q;for(let d=3;d*d<=x;d+=2)while(x%d===0){a.push(d);x/=d}if(x>1)a.push(x);C.set(p,a)}
let S0=f(55,36);for(let h=1,xx=2;xx<=B+1;h++,xx*=2)for(let w=0,x=xx;x<=B+1;w++,x*=5)if((h+w)%2)S0=sub(S0,f(2,x));
let s=f(1,B),S=add(S0,div(mul(f(5,3),s),sub(one,s)));
let source=div(mul(add(one,f(1,1024)),add(one,f(1,15625))),sub(one,mul(s,s))),T=f(B+2,B);
function build(r,force=new Map()){
 const root=new Set(r===null?[3,13]:[13]),known=new Map([[7,13],...force]);if(r!==null)known.set(3,r);
 const V=new Map();
 for(let p of primes){if(p>3&&p%3!==1&&p!==r)continue;let set=new Set([p]),valid=true;
  for(let q of C.get(p)){if(root.has(q)||(known.has(q)&&known.get(q)!==p)||!V.has(q)){valid=false;break}
   for(let x of V.get(q).set){if(set.has(x)){valid=false;break}set.add(x)}if(!valid)break}
  if(!valid)continue;
  let l=C.get(p).length?Math.min(...C.get(p).map(q=>V.get(q).l)):p;
  V.set(p,{set,l});
 }
 return {V,root,known};
}
function cap({V,root,known}){
 let path=new Map(),best=new Map();for(let [p,u] of V){let q=C.get(p).find(q=>V.get(q).l===u.l),v=mul(f(p+1,p),q===undefined?one:path.get(q));path.set(p,v);
  if(known.has(p)){let z=V.get(known.get(p));if(!z||z.l===u.l)continue}else if(!root.has(p))v=mul(v,T);
  if(!best.has(u.l)||gt(v,best.get(u.l)))best.set(u.l,v);
 }
 let ans=source;for(let v of best.values())ans=mul(ans,v);return div(ans,sub(one,S));
}
let base=cap(build(null)),large=mul(base,f(302,300));if(!gt(two,base)||!gt(two,large))throw Error('base');
console.log('tail',String(S0[0]),String(S0[1]));console.log('base',up(base),'large',up(large));
let left=[];for(let r of primes){if(r>300)break;if(r%3!==2||C.get(r).filter(q=>q===3).length!==1)continue;
 let a=build(r);if(!a.V.has(r)){console.log(r,'invalid');continue}
 let forced=new Map();for(let p of a.V.get(r).set)for(let q of C.get(p))forced.set(q,p);
 let b=build(r,forced);if(!b.V.has(r))throw Error('forced');let c=cap(b);console.log(r,up(c));if(!gt(two,c))left.push(r);
}
if(String(left)!=='11,23,29,47,59')throw Error('survivors');
function pow(a,e,m){let r=1;for(let i=0;i<e;i++)r=r*a%m;return r}
if(pow(2,14,29)!==28||pow(2,2,29)===28||pow(2,14,113)!==112||pow(5,7,29)!==28||2**14+1!==5*29*113||2**10+1!==25*41||5**2+1!==2*13||41+1!==2*3*7)throw Error('source');
console.log('survivors',...left);console.log('PASS');
