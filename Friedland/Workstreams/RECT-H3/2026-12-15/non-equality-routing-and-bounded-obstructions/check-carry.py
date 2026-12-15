from math import gcd
a,b,c=13,37,42
L=a+b-2; r=(a*b*c+L+c-1)//(L+c); E=a*b-r
pairs=[(s,s+1) for s in range(2,a) if s*(L-s+1)<E<(s+1)*(L-s)]
assert len(pairs)==1
s,t=pairs[0]
J=t*L-E; g=gcd(L,J); W=s*(s-1); u=t*c-r; v=c-u; R=L%J
assert (r,L,J,g,W,u,v)==(225,48,32,16,20,27,15)
assert g%2==0 and g>=J-W and 0<R<J<L
x=[(-i*R)%J for i in range(u)]
need=[(L-J-x[(k-2)%u]+x[(k-1)%u]+J-1)//J for k in range(u)]
assert min(need)>=0 and max(need)<=L//J and sum(need)==14<=v
assert all(0<=z<=W and z%2==0 for z in x)
assert sum(need)==(u*(L-J)+J-1)//J
print("Cyclic carry replays 14 donor groups for 27 targets; 15 groups available.")
