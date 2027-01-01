# Exact finite symmetric N=192k+97 capacity threshold k≥6
2027-01-01. Immutable supplement to main residue97 candidate (vertical prior2 repair + combined relay). This verifies exact finite counts for every k≥6 (N≥1249), not asymptotic only. Full physical theorem conditional until independent audit. 

With actual arithmetic in main proof:
 N=192k+97, G0=384k+192, R=63k+33, B=64k+32,c0*=26k+14,q0=205k+103,u=90k+46,
 h=9216k²+9348k+2370,h_low=144k+74,h_high=144k+75,
 s=141k+71≤4m+2n=162k+82.
All block width3 because N≡1 mod3. 
Physical row count 2R+B+10=190k+108≤N for k≥6 (margin2k−11). Direct P lists 2c0≤N−B−10, may reuse relay rows at different B_D as actual proof. B distinct occupancy B+R+c0+5=153k+84≤N. Portal V=c0−p≤c0, one target y + exception y_new, repair rows separate. Exact path star quotas q0 minus true portal size each vertex, both positive because q0−c0=g0>0. 
Conservative Rforce=4G0+c0+2+B+R(u+3)+20, Cexcl=(R+2)B+4. H0=h+q0,s0=N²−H0. Previously executed symbolic expansion (no tensor):
```python
import sympy as s
k=s.symbols('k',nonnegative=True)
N=192*k+97;G0=2*N-2
Rk=63*k+33;B=64*k+32;c0=26*k+14;q0=205*k+103;u=90*k+46
h=9216*k*k+9348*k+2370;hj=144*k+75
R=4*G0+c0+2+B+Rk*(u+3)+20
X=(Rk+2)*B+4;H0=h+q0;s0=N*N-H0;Ppre=Rk*(u+3)+4*B+20
sj=3*N*N-(G0-1)*hj-3*h-2
nres=9*N-3*hj-2
for key,v in [('h-R',h-R),('s0-X',s0-X),('eligible-H0',(N-5)*N-X-H0),('Hall',h-Ppre-hj-N),('s_j neutral',sj-7*hj-nres),('safe aux',(120*k+48)*(62*k+23)-(40*k+21)-22-2*hj),('C0 role bound ceil',(26*k+15)*B-Rk*c0)]:
 print(key,s.expand(v))
```
Actual stdout (exit0):
```
h-R 3546*k**2 + 1665*k - 83
s0-X 23616*k**2 + 23439*k + 5812
eligible-H0 23616*k**2 + 22479*k + 5327
Hall 3546*k**2 + 2699*k + 433
s_j neutral 27648*k**2 + 25092*k + 5619
safe aux 7440*k**2 + 5408*k + 911
C0 role bound ceil 26*k**2 + 52*k + 18
```
All positive k≥6 (even k≥1 for h−R). Thus exact retained H0 completion outside three reserve and two target rows, true original complement radials count, ordinary Hall remaining and reserve E labels fit. h_j high worst case for s_j−7h_j−nres and named role. Per-sector designated role bound 89k+69 <h_low margin55k+5, derived in main from R+ceil(R c0/B)≤R+26k+15, branch half assignment each ≤2 (k≥1), root ≤1, special1, bridges≤12 and repair roles≤3. Actual Ppre bound includes R(u+3), 4B covers all special/repair and constant leftover jobs. B_safe/large partial E tile exact floor capacity and safe-only requirement as main; Ftile−needed≥1344k²−388k−498>0 k≥1. Bzero/bridge restricted labels≤22 per active slot by two target y rows forced center verticals + selected exceptional few, all other-local simple radial reps ceil(6 h_j/3)=2h_j allocated from safe. The exact safe aux polynomial above verifies. 
Thus every asserted capacity inequality holds for all k≥6; no hidden asymptotic claim, no previous symmetric residue reevaluation. Remaining independent audit is genuine vertical shifted repair normalized derivative and combined tree/mask/source owner support, not arithmetic. All original S_j total=r by prior same algebra, actual rank conclusion conditional on complete physical proof. 
