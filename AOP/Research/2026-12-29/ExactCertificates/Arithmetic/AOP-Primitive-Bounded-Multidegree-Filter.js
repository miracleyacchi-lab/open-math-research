// Exact safe integer arithmetic for this finite diagnostic range; no rank claims.
const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
function nu(e){let n=0;while(n*(n+1)/2<e)n++;return n}
function gate(a,b,c){let L=a+b-2,D=L+c,N=a*b*c,m=Math.floor(N/D),Delta=(m+1)*D-N;if(N%D===0)return {perfect:true};let G=lcm(gcd(m,a),lcm(gcd(m,b),gcd(m,c)));if(G+nu(G)+1>Delta)return {oldClosed:true};let residue=new Uint8Array(c);for(let u=0;u<=L;u++)residue[m*u%c]=1;for(let e=G;e+nu(e)+1<=Delta;e+=G)if(residue[e%c])return {conditional:false};return {conditional:true,a,b,c,m,Delta,G};}
let out={};for(let a of [3,4,5,6,7]){let t={oldOpen:0,newConditional:0,examples:[]};for(let b=a;b<=120;b++)for(let c=a+b-1;c<(a-1)*(b-1);c++){let x=gate(a,b,c);if(x.perfect||x.oldClosed)continue;t.oldOpen++;if(x.conditional){t.newConditional++;if(t.examples.length<12)t.examples.push(x)}}out[a]=t}
console.log(JSON.stringify(out,null,2));