// Exact replay: rational caps, low-a factor equations, bounded-shadow graph.
let n=1n,d=1n;for(const p of [3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n]){n*=p*p+1n;d*=p*p;}
n*=124n;d*=123n;const ck=(b)=>{if(!b)throw Error("check failed")};
ck(9n*n<11n*d);ck(17n*11n*20n<2n*16n*9n*13n);ck(9n*11n*3n*25n<2n*8n*9n*2n*26n);
let p1=[],p2=[];for(let x=3;x<=15;x+=2)for(let y=x+2;y<=43;y+=2){if(3*(x+1)*(y+1)===4*x*y)p1.push([x,y]);if(5*(x+1)*(y+1)===8*x*y)p2.push([x,y]);}
ck(JSON.stringify(p1)==="[[5,9]]"&&JSON.stringify(p2)==="[[3,5]]");
let count=0;for(let b=2;b<=80;b++)for(const S of [[2],[2,3],[2,5],[2,3,5],[2,7],[2,3,7]])for(let v=1;v<b;v++){if(S.some(q=>v%q===0))continue;let u=b+v;for(const q of S)while(u%q===0)u/=q;let m=(b+v)/u;if(u>=b||m<2||m%2)continue;ck(S.every(q=>u%q));ck(m*u-b===v);count++;}
ck(count===3454);console.log("PASS",JSON.stringify({low_a:[p1,p2],shadow_edges:count}));
