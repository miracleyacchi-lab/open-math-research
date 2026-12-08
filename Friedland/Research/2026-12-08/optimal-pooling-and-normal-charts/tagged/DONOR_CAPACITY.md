# Exact elimination of every donor count and pair variable

2026-12-08 JST. This is an arithmetic consequence of the proved actual
donor and repaired receiver lemmas. It is valid at arbitrary parameter
sizes. It is not a theorem that its final gate always passes for the
original critical rank.

## 1. Inputs and the exact question

Fix integers m>=6, D>=1, H=m^2-r, and a total T of donor own points.
For each of D donors we need integers t_i,p_i with

```
2<=p_i,        2p_i<=t_i<=m,
p_i<=(m-1)t_i-H,
sum_i t_i=T.
```

The last local inequality is exactly the actual repeated-pair donor
saturation condition `r-t_i>=m(m-t_i)+p_i`. For a receiver demand W,
the donor supply gate is `sum_i p_i>=W`. We compute the largest possible
supply P_max in closed form, then this gate is exactly `P_max>=W`.

## 2. A parity allocation formula

For n>=1, l<=u and nl<=S<=nu, define

```
l_even=l+(l mod2),       u_even=u-(u mod2),
o=max(S mod2, n*l_even-S, S-n*u_even, 0),
F(n,S,l,u)=(S-o)/2.
```

Then F is exactly the maximum of `sum floor(t_i/2)` for n integers
`l<=t_i<=u` with sum S. For n=0 define F(0,0,l,u)=0, and do not use
F(0,S,l,u) when S!=0.

Proof: let o' be the number of odd t_i. Necessarily `o'=S (mod2)`.
Even entries are at least l_even and at most u_even. Odd entries can
lower the lower sum bound, or raise the upper sum bound, by at most
one each. Thus `o'>=n*l_even-S` and `o'>=S-n*u_even`, as well as
`o'>=S mod2`. This proves o' >= o and the claimed upper bound on F.

All entries in the maximum defining o have parity S, except the harmless
zero; hence o has parity S. Feasibility of S in [nl,nu] gives 0<=o<=n.
Assign o entries odd parity and the other n-o even parity. Give each
its least allowed value of that parity. The bounds defining o ensure
this sum is no larger than S, and the analogous greatest values have
sum no smaller than S. Both endpoint sums have parity S. Increase
entries by two, without exceeding their allowed maxima, until their
sum is S. This constructs the desired counts. If l=u is odd, o=n;
if l=u is even, o=0. Therefore parity classes with an empty allowed
interval never occur among the entries actually selected.

This proof is also a direct constructive algorithm for the optimal
counts. It does not assume a balanced arrangement has the right parity.

## 3. Only one donor count can have a capacity deficit

Put h=m-1 and

```
tau=max(4,ceil((H+2)/h)),
p0=min(floor(tau/2), h*tau-H),
delta=floor(tau/2)-p0.
```

There is no donor configuration if `tau>m` or `T<D*tau` or `T>D*m`.
If these fail no further calculation is needed. Otherwise every donor
must have `tau<=t_i<=m`, and every such count has capacity at least two.
Its largest possible pair count is

```
p_max(t)=min(floor(t/2), h*t-H).
```

At t=tau this equals p0. At every t>=tau+1 it is simply floor(t/2):
indeed `h*tau-H>=2`, so `h*t-H>=h+2=m+1`, while `floor(t/2)<=m/2`.
Consequently tau is the ONLY count whose capacity can be smaller than
floor(t/2). In particular delta is a nonnegative integer.

## 4. The closed formula

Assume the feasibility interval in Section3 holds.

If delta=0, then

```
P_max=F(D,T,tau,m).
```

If delta>0, put

```
j=min(D,T-D*tau),
Q=T-(D-j)*tau.
```

Then

```
P_max=(D-j)*p0 + F(j,Q,tau+1,m),
```

with P_max=D*p0 when j=0. No search over t_i, p_i, or an auxiliary
integer remains in this expression.

Proof of the second case: call a donor active if t_i>tau. If fewer than
j donors are active, then some active donor has t_i>=tau+2, because
otherwise the total increment above D*tau would equal the active count.
Move one point from that donor to a donor currently at tau. At the
receiving donor the capacity gain is

```
floor((tau+1)/2)-p0 = delta+(tau mod2) >=1.
```

At the losing donor both old and new counts exceed tau, so the capacity
loss is at most one. Thus this operation cannot lower total capacity.
Repeating it yields exactly j active donors. The inactive ones contribute
(D-j)p0; the active ones have counts in [tau+1,m], sum Q, and capacity
floor(t_i/2). Apply Section2. Conversely its constructed maximizing counts
and p_i=p_max(t_i) satisfy all original inequalities, proving equality.

The interval for the j active donors is automatically feasible. When
T-D*tau<D, each active donor has increment one. Otherwise j=D and
the original interval bounds give D(tau+1)<=Q=T<=Dm.

## 5. Application to arbitrary receiver allocations

For G triple receivers with own counts m+v_g, let

```
a=3G+2D,
T=r-sum_g(m+v_g),
e_g=r-m(m+2-2v_g)/3,
W=sum_g max(0,v_g-floor(3e_g/2)).
```

Assume `3|m`, each v_g>=1, m>=6v_g, and every e_g>=0. Then the
repaired actual donor construction exists for THESE receiver choices
if and only if the feasibility interval in Section3 holds and

```
P_max>=W.
```

The necessity here is for the explicit construction's donor inequalities,
not for generic tensor rank. Failure of this gate is not a defect proof.
Its sufficiency gives r original full tangent points using the actual
common-factor construction in `PROOF.md`. At
`r=ceil(am^2/(a+2m-2))` it gives the original critical-rank conclusion.

For equal v_g=v, there are only G,D,v choices left; the D own counts and
the D pair counts have all been eliminated exactly. This removes their
combinatorial search at ANY dimension and gives explicit maximizing
counts by the parity construction. It does not assert that some G,D,v
passes the gate for every originally allowed a,m.

## 6. Validation boundary

`capacity_check.py` compares Section2 against a direct integer dynamic
program and compares the donor formula against a second direct dynamic
program using the ORIGINAL local capacities at every donor count. The
small domains are transcription controls for the proved formulas. The
new all-dimensional result is the exchange and parity argument above.

In the illustrative critical format (27,36,361), G7,D3,v4 give T81,
tau27,p0=10,delta3,j0 and exact P_max30. The repaired demand is21,
whereas the earlier demand was28. The explicit p_i=7 configuration in
`PROOF.md` intentionally uses less than the maximum supply.
