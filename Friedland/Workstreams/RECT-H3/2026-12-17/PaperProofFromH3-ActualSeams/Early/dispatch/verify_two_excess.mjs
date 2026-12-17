const cases=[
 [[16,27,37],[16,181,191],4],
 [[17,117,119],[17,163,165],11]
];
function check(x){if(!x)throw Error("arithmetic mismatch")}
function data([a,b,c]){
 const S=a+b+c-2,N=a*b*c,R=Math.ceil(N/S),E=a*b-R,sigma=R*S-N;
 return {a,b,c,S,N,R,E,sigma,L:a+b-2};
}
for(const [start,finish,J] of cases){
 const u=data(start),v=data(finish),r0=(u.a*(u.b+u.c-u.a+2)+J)/4,q=u.R-r0,excess=Math.max(0,u.sigma-q);
 const d=u.N-u.S*r0,steps=(v.b-u.b)/2;
 check(J<=u.a-3&&Number.isInteger(r0)&&q>=0&&d>0&&Number.isInteger(steps)&&steps>0&&v.c-u.c===2*steps&&v.R===r0+steps*u.a);
 check(d-J*steps===-v.sigma&&excess<=v.sigma);
 if(u.a===16)check(u.b<=3*u.a);else{const f=i=>i*(u.L-i+1);check(f(8)<=u.E&&u.E<f(9)&&u.E<=8*u.L);}
 console.log(JSON.stringify({start,finish,J,r0,q,d,steps,startSlack:u.sigma,excess,targetSlack:v.sigma}));
}
