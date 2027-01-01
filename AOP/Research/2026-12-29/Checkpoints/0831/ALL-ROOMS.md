# Complete local-congruence classification for every fixed integer room in all 28 strict physical-star slope pairs
2027-01-01. Sequel to PrimeBox nonaffine existence and arbitrary-room two-critical theorem. Separate source, previous versions unchanged. Proposed independent audit. This characterizes which signed integer rooms are arithmetically possible within this exact star count and proves unboundedly many full-rank examples for every permitted fixed room, not every individual dimension format or any unrestricted AOP/Lean claim.

## 1. Statement
The strict geometric pairs P are m=4,5 with δ=1..4; m=6,7 with δ=1,2; m=8..23 with δ=1. Set n=δ+1. Fix any integer R. For exact arithmetic profile
    d=mp+1, c=mr+1, a+b=m(δ p−r−R)+δ+2,
    D=mn p+n−mR, M=abc, e=d−p,
    h=(M+n p−R)/D−1, s=e+d h
with positive physical dims and all integer counts, the complete admissibility rules within P are:
- m even, δ=1, OR (m,δ)=(4,3): R must be even.
- (m,δ)=(5,4): R mod5 belongs to {0,3,4}.
- (m,δ)=(6,2): R mod3 belongs to {0,1}.
- all other pairs in P: every integer R is admissible.

For every excluded R there exists NO integer arithmetic profile (not only no positive seed or strict gate). For every admissible FIXED R and every sufficiently small fixed compact box about any strict feasible slopes, infinitely many integer formats exist satisfying all physical gates, with Ω(q) such formats for each sufficiently large prime q in an explicit residue class, and both critical ranks hence every secant rank attained by earlier physical theorem plus arbitrary-room supplement. For different R these are independent fixed-R theorems, no uniform onset in growing R. This supersedes seed-existence uncertainty within P; earlier explicit affine-line generators remain separate explicit families. It is not a necessary condition for Segre nondefectivity or for other count/width constructions.

## 2. Necessary local obstruction
Exact combined congruence from previous arbitrary-room supplement is
    M ≡ R−n p (mod D);
this is equivalent to full integrality of h,s, not just room divisibility. For any prime ℓ dividing both m and n, ℓ|D, c=d=1 modℓ, and a+b=1 modℓ by exact relation (δ+2=n+1). Thus a(1−a)=R modℓ, equivalent to a²−a+R=0. Enumerate common prime cases among EXACT list P:
- Even m,δ=1 gives n=2, and m4,δ3 gives n=4; common ℓ=2. a(1−a)≡0 always, so R even necessary.
- m5,δ4 gives n=5; values a(1−a) mod5 are 0,3,4 only (a=0,1;2,4;3); therefore stated mod5 restriction.
- m6,δ2 gives n=3; values a(1−a)=0,1 only (a=0,1;2).
- Every other pair gcd(m,n)=1 by direct list.
This proves each exclusion for all integer arithmetic profiles, for arbitrary R even if positivity ignored. No seed/root search limitations.

## 3. Sufficient exact congruence modulo G=gcd(mn,n−mR)
For admissible R put A=mn, B=n−mR, G=gcd(A,B)>0. Here B can be negative or zero; positive gcd convention. We give a FIXED residue a mod G solving full combined congruence modulo G for EVERY p,r (not only those later chosen), and compatible with c≡1 modm.
(i) gcd(m,n)=1. Since gcd(m,B)=gcd(m,n)=1, all common factors of A,B divide n; indeed G=gcd(n,B)=gcd(n,R), since m unit mod n. Thus n,R divisible G. Choose a≡0 modG; then M=abc≡0=R−n p modG for all p,r. No restriction on c and no compatibility condition with a+b relation.
(ii) m even, δ=1 (n=2), R even. B=2−mR≡2 mod4, so v2(B)=1, and no odd common prime of A=2m and B (because an odd divisor of m cannot divide2). Hence G=2 exactly. Both m,n divisible G, c≡1 and a+b≡1 modG. Choose a≡0; then M≡a(1−a)=0=R−n p modG. Every r permissible, c≡1 modm automatic.
(iii) m4,δ3 (n=4), R even. A=16, B=4(1−R) with odd factor, so G=4. Choose a≡0 mod4 when R≡0 mod4, else a≡2 mod4, giving a(1−a)≡R mod4. Again m,n divisible G, so c≡1,a+b≡1,n p≡0 modG for all p,r.
(iv) m5,δ4 (n=5), admissible R≡0,3,4 mod5. A=25, B=5(1−R); since R≠1 mod5, G=5. Choose a residues 0,2,3 respectively giving a(1−a)=0,3,4. Both m,n divisible G, as above.
(v) m6,δ2 (n=3), admissible R≡0,1 mod3. A=18, B=3(1−2R) odd, factor 1−2R nonzero mod3; G=3. Choose a residues 0,2 respectively yielding a(1−a)=0,1. Both m,n divisible G.
These are all cases. Thus for every admissible R, reducing a by the chosen residue modulo G enforces exact combined congruence modulo G without any extra compatibility constraint on p,r or c. In particular the simultaneous requirement c≡1 modm is in a DIFFERENT integer factor variable; no conflicting CRT condition. For G=1 all a residues allowed.

## 4. Prime-box theorem for all admissible integer rooms
Choose primes q≡B/G mod A/G, infinite by Dirichlet since gcd(A/G,B/G)=1; exclude finitely q dividing G,m,n or ≤3. Set p=(G q−B)/A integer eventually positive. Then D=Gq and p/q→G/A>0. In any sufficiently small fixed strict feasible slope box for a/p≈x, c/(mp)≈z, take integer AP intervals a with the §3 residue step G and c≡1 modm step m. Steps both prime to q, lengths positive constant ×q and at most q for small enough fixed boxes. Define r=(c−1)/m and b=m(δ p−r−R)+δ+2−a; c,r,b actual integers. Mod q combined arithmetic requirement is
    M=abc≡R−n p≡n/m
because D=mn p+n−mR≡0. Also a+b+c=D+3−d≡3−mR/n. Hence require exact plane curve congruence
    a c(3−mR/n−a−c)=n/m mod q.
No division by d or R, works all R including zero, and T=n/m nonzero. Earlier PrimeBox theorem proves for fixed S=3−mR/n,T=n/m and such AP intervals that the number of curve points is |I||J|/q+O(√q log²q), hence Ω(q) distinct integer solutions. It used absolute irreducibility with discriminant simple valuation at0, smooth infinity points and one simple pole of any nonzero linear function, Hasse–Weil/Bombieri and elementary Fourier completion; no rational point existence or seed used. By §3 combined congruence holds mod G; prime q coprime G gives exact mod D via CRT. Thus h,s integral with all original identities. Positive dimensions and h,r,g0 for large p in interior boxes. The uniform strict-margin-to-actual-integer-gates proof in PrimeBox and arbitrary-room supplement applies literally: fixed R enters only O(1) offsets and h=Θ p²+O(p) uniformly. Earlier general physical star theorem proves rank at s; arbitrary-room two-critical supplement proves opposite rank using one-source deletion or one common y extension. Thus every constructed sufficiently large format has all ordinary secant ranks nondefective. Proof complete within exact stated dependencies.

For R∈{−1,0,+1}, rules recover precisely 24 exclusions and 60 admissible from previous PrimeBox note; those proofs need not be recomputed. Fixed larger rooms now all classified without finding individual seeds. No statement that forbidden rooms are intrinsically defective (different star widths/point allocations may cover those tensor formats) or that every format with admissible room meets strict gate.

## 5. Tiny exact residue replay (not the proof of unbounded existence)
The rules and G depend periodically on R mod mn. Following exact check confirms all residue classes for all P, and is independent of rational-root or large geometric arithmetic. Proof above is family-level and does not rely on bounded numerical testing.
```python
from math import gcd
pairs=[(m,j) for m in range(4,24) for j in range(1,m+1)
       if (m in(4,5) and j<=4) or (m in(6,7) and j<=2) or (8<=m<=23 and j==1)]
def classify(m,j,R):
 n=j+1;G=gcd(m*n,n-m*R)
 if gcd(m,n)==1:return True,0
 if m%2==0 and j==1:return R%2==0,0
 if (m,j)==(4,3):return R%2==0,0 if R%4==0 else 2
 if (m,j)==(5,4):return R%5 in(0,3,4),{0:0,3:2,4:3}.get(R%5)
 if (m,j)==(6,2):return R%3 in(0,1),{0:0,1:2}.get(R%3)
 raise AssertionError((m,j))
for m,j in pairs:
 n=j+1
 # G and combined local polynomial classes periodic in R mod mn.
 allowed=[]
 for R in range(m*n):
  G=gcd(m*n,n-m*R);ok,a=classify(m,j,R)
  if ok:
   if gcd(m,n)==1:
    assert G==gcd(n,R)
    # R-np≡0 for all p, choose a≡0
    assert R%G==n%G==0
   else:
    assert m%G==n%G==0
    assert (a*(1-a)-R)%G==0
   allowed.append(R)
  else:
   # Verify obstruction modulo some common prime.
   # For each common prime check exact quadratic residue requirement.
   g=gcd(m,n)
   ell=[l for l in range(2,g+1) if g%l==0 and all(l%k for k in range(2,l))]
   assert any(all((x*x-x+R)%l for x in range(l)) for l in ell)
 print(m,j,len(allowed),"of",m*n,"R-residues; rule",("all" if gcd(m,n)==1 else "nontrivial"))
print("PASS")

```
Output exit 0:
```
4 1 4 of 8 R-residues; rule nontrivial
4 2 12 of 12 R-residues; rule all
4 3 8 of 16 R-residues; rule nontrivial
4 4 20 of 20 R-residues; rule all
5 1 10 of 10 R-residues; rule all
5 2 15 of 15 R-residues; rule all
5 3 20 of 20 R-residues; rule all
5 4 15 of 25 R-residues; rule nontrivial
6 1 6 of 12 R-residues; rule nontrivial
6 2 12 of 18 R-residues; rule nontrivial
7 1 14 of 14 R-residues; rule all
7 2 21 of 21 R-residues; rule all
8 1 8 of 16 R-residues; rule nontrivial
9 1 18 of 18 R-residues; rule all
10 1 10 of 20 R-residues; rule nontrivial
11 1 22 of 22 R-residues; rule all
12 1 12 of 24 R-residues; rule nontrivial
13 1 26 of 26 R-residues; rule all
14 1 14 of 28 R-residues; rule nontrivial
15 1 30 of 30 R-residues; rule all
16 1 16 of 32 R-residues; rule nontrivial
17 1 34 of 34 R-residues; rule all
18 1 18 of 36 R-residues; rule nontrivial
19 1 38 of 38 R-residues; rule all
20 1 20 of 40 R-residues; rule nontrivial
21 1 42 of 42 R-residues; rule all
22 1 22 of 44 R-residues; rule nontrivial
23 1 46 of 46 R-residues; rule all
PASS

```
No Lean. No re-running previous accepted families; strictly generalized arithmetic and consumption of earlier mathematical theorems. General AOP other profiles and shapes remain open.