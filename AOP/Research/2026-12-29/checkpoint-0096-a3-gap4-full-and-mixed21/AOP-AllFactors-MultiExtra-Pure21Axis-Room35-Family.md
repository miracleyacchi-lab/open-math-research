# Infinite pure 21-axis two-thirds-extra family

Status: exact arithmetic and block application, conditional only on independent acceptance of the ternary FinalRotation-Saturation theorem. Unlike the earlier pure c=3 family, this exploits seven simultaneously consumed true mixed ternary blocks in a larger selected axis.

For each prime p≥11 with p≡3 mod4, put
D0=(3^p−1)/2, D=5D0, c=21, L=D−21.
The integer L is even. Let b=(p−9)/2 (a positive odd integer), a=(L−4)/2−4b. The other product Y consists of one vector dimension5, b dimensions9, and a dimensions3. For every such p, a>0; e.g. p=11 gives L=442844 and b=1; the exponential in p dominates the linear correction thereafter. Its projective sum is 4+8b+2a=L and ambient M=5·3^E with E=a+2b=(L−4)/2−2b. Add one vector dimension21. The full format has tangent dimension D=L+21, ambient N=21M.

E+1=(5·3^p−51)/4−2b. Modulo p, Fermat 3^p≡3 gives the first term −9, while 2b=p−9, hence p|E+1. As 3^p≡1 mod D0, the integer s0=(3^(E+1)−1)/D0 satisfies 3M=s0D+5. Modulo3, D0≡1 ⇒ s0≡2. Modulo4, 3^p≡11 mod16, so the first term in E+1 is 1 mod4; b odd ⇒ E+1≡3 mod4. Then D0≡3 mod5, 3^(E+1)≡2 mod5, giving s0≡2 mod5. Write s0=3t+2. The pure lower critical rank of X is
s=7s0=21t+14,
N−sD=35 (between zero and D).
No vector factor dimension divides s: s≡2 mod3, s≡4 mod5, s≡14 mod21. The primitive gcd-based divisor is G=lcm(gcd(s,3),gcd(s,5),gcd(s,9),gcd(s,21))=7. The direct grouped full-rank lower method along a single complete factor therefore does not apply. This is not a claim that no same-sign split is possible; splitting the dimension21 axis into seven blocks is precisely useful.

For the chosen c=21 axis, the effective remainder is
q=M−t(L+21)−14=(2L+5)/3.
Now specialize the full s marks into seven disjoint ternary coordinate blocks, with 3t+2 marks per block. Each block has common pure directional budget 6(3t+2), from all other full marks, actual q unchanged, and exact room 3q−2L=5. The FinalRotation theorem gives the exact expected lower rank in each true mixed block. It applies with r=(2L+11)/3, k=(L−11)/3, h=8, L≥442844. The size gates M≥(L+2)^5 and t≥e3 follow directly since E=(L−4)/2−p+9≥L/3, so M≥3^(L/3) and t=(M−(2D+5)/3)/D; the elementary exponential lower bound 3^(L/3)≥(L+21)^5 holds already at L=442844 and monotonically thereafter. There are far more than nine other factors, and h≤min(L/4,k).

Explicitly H2dim≤L²/2, H3dim≥(L³−24L²)/6, B≥(L³−27L²−3L)/6. Thus (R+1)B≥L³−27L²−3L>L³/2+(5/3)L²+2L≥rH2dim+Lr+2kr+L+r, proving gate A. As in the room-five primitive c=3 calculation, P0≤L³/2+(5/3)L², r−k−2≥L/3, and N0≤(13/6)L²+5L+1. Consequently
binom(r,3)−(binom(L+2,3)−H3dim)
≥(4/81)L³−(9/2)L²−L/3>N0+1
for L≥442844, proving gate B.

All seven genuine local rank-opens pull back to simultaneous nonempty opens of the full mark parameter space; blockwise rank sum supplies exactly sD lower independent rank. The earlier two-radial defect≤1 per mixed block gives only total defect≤7, which the primitive G=7 congruence cannot eliminate; hence the full rotation result is actually consumed here.

For the neighboring upper rank s+1, s≡2 mod3 ⇒ 3|s+1. Choose another vector dimension3 axis (a>0) and write s+1=3T. Its other-factor product has M'=N/3=7M and tangent dimension D_Y=D−2. We have T=M'/D+(D−35)/(3D)<M'/D+1. The original Blomenhofer–Casarotti Corollary 3.5 guarantees T independent other-factor tangents because T≤M'/(D−2)−(D−2); indeed M'≥D^4 makes the difference 2M'/(D(D−2)) large enough. Group T marks per ternary basis slice, with 2T actual generic simple marks in each from the other slices, giving min(M',TD)=M' in every slice since (s+1)D>N. This proves the true full upper rank. Downward independence and upward fullness show all ranks of these formats are nondefective under the stated audited local theorem. This uses no assumed mixed-state gcd divisibility and makes no literature priority claim.
