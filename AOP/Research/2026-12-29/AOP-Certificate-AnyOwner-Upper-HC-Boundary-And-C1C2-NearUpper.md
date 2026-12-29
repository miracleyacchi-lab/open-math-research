# Actual upper owner-slot boundary and C1/C2 near-critical upper mixed ranks

This complements the corresponding lower theorems. It proves genuine upper mixed ranks in the displayed scopes, not an automatic pure global nonperfect parent theorem.

## 1. Upper owner-slot boundary for arbitrary K

Let W have ambient M and C=w−1≥0, A,B dimensions n,m, K true own full points, inclusive B/A counts R=K+α_B, S=K+α_A. Suppose upper expected count
   R m+S n+K C=M n m+e,  e≥0.
Let H=(M−1)n−R. Assume
   0≤H≤C,  m≥K,  e≥K(C−H),
and availability of the accepted actual projected directional packet for these old R radial marks. If H=0, the packet theorem is elementary: take R true coordinate radial labels killing all but one W coordinate in every A-basis position, then Q=A and independent D/B coordinate labels attain min(α n,m' n) for any remaining packet width m'. This is a nonempty physical rank-open. For H>0 use the established literal gate.

Choose the R true old W×A pure labels generic, including the K distinguished owners. Their radial span L is independent. At each fixed owner its actual base tangent has dimension n+C+1. The other R−1 genuine pure labels can be chosen to span the quotient by that tangent because
   R−1=(M−1)n−H−1 ≥ (M−1)n−C−1 = M n−(n+C+1).
Pure vectors span the quotient, so this spanning condition is a nonempty polynomial rank-open for each owner; it intersects the old radial-independence open and all other owner opens on the same irreducible label parameters. Consequently the projected base tangent of each owner fills all Q=(W⊗A)/L, dim n+H. In particular we do not assume independent n+C directions when H<C; the excess owner columns there are allowed to be dependent.

Assign K independent coordinate B labels to the owners. Quotient their common B radial span L⊗B. The owner residual tangents fill their K disjoint Q slots. Put every external A-fiber label in a complementary B' of dimension m−K. Their total capacity is
   α_A n=(n+H)(m−K)+e−K(C−H) ≥ (n+H)(m−K).
The accepted projected packet theorem gives full rank in these slots, by a common nonempty open on the same actual old/new parameters and the projected owner tangent opens. If m=K there is no complement to fill, and it suffices to choose any remaining external labels already in B. Thus the whole actual mixed state is full rank. This is the upper converse to the earlier H≥C lower owner-slot boundary, including the H=C perfect case.

## 2. One-axis upper terminal

For one owner and n=1, the true old W radial labels have independent span L of dimension P (under the stated natural density below). Projecting the own W tangent gives rank min(w,M−P) by the same simple pure-radial general position argument as in the lower terminal. Its owner B slot rank is that number. External A-fibers are genuine simple W×B points, and their projected vectors span the entire residual quotient; choose enough generically to fill. The needed count is
   α_A≥m(M−P)−min(w,M−P).
The literal upper expected equality gives α_A=m(M−P)−w+e. Thus it holds if the natural upper owner gate H_B=(M−1)−P≥C−e, including when H_B<C. If H_B≥C it holds automatically. This covers axis1 (or its transpose) with the gates used below.

## 3. C1/C2, one owner, near-upper slack

Let C=w−1∈{1,2}, so the possible physical cores have M=3,4 or M=4,6,8 respectively. One genuine owner, inclusive counts P,Q, exact upper slack e with
   M n m+e=P m+Q n+C,  0≤e≤C,
   T=C−e (nonnegative),
   1≤P/n≤M−1, 1≤Q/m≤M−1,
   H_B=(M−1)n−P≥T, H_A=(M−1)m−Q≥T.
Then the true mixed rank is full. The two H gates are the natural owner projection gates for the allowed upper redundancy: if H<C, the unavoidable own tangent rank loss C−H must not exceed e.

The e=0 cases were already proved by the C1/C2 perfect theorems. For e≥1, T∈{0,1}. If either H≤C, use §1 with K=1 since H≥T is exactly e≥C−H; the actual projected packet gate is available for all these density ranges (even M full selected core, M3 active-three). Axis1 uses §2. Thus assume both H_B,H_A>C and n,m≥2. 

If n>m, choose the exact zero-owner A peel n0=m/gcd(Q,m), put all owner data in n1=n−n0, and allocate B external labels P0=(M−Q/m)n0 in the zero block. This is integral and its directional-only count is exactly full, actual rank by the projected theorem at the lesser density. The residual has P1=(M−Q/m)n1−T/m, unchanged Q, exact same upper slack e. Its lower density is valid because
   P1−n1=(H_A n1−T)/m≥0,
using H_A>C≥T. Upper density follows T≥0 and u=M−Q/m≤M−1. So P1≥1 and the external allocation is allowed. Its new H_B1=(Q/m−1)n1+T/m satisfies H_B1≥T: if T=0 it is nonnegative, and if T=1 it is a positive integer. H_A unchanged. Thus the residual has all the literal gates and smaller n+m. Actual full ranks of the zero and owner blocks combine under the same shared-label common-open argument as the earlier perfect peel. If m>n use the transpose.

If n=m, exact equality implies n|T. For T=1 this forces n=m=1 already covered. For T=0, P+Q=M n. If gcd(Q,n)>1, the exact A peel width n/gcd(Q,n)<n gives the same reduction. Otherwise gcd(Q,n)=1; choose n0 with 1≤n0<n and Q n0≡1 modn, n1=n−n0. Allocate the zero-owner strip B count P0=ceil((M−Q/n)n0). Its exact expected count is one OVER ambient because Q n0 has residue1. Its two densities lie in [1,M−1] (u=M−Q/n in this interval, rounding a count on integer width n0 cannot exceed the integral upper capacity), so the accepted directional packet theorem gives actual full rank for this overfull zero-owner strip. The residual P1=(M−Q/n)n1−1/n has T1=1, or slack e1=e−1≥0. Its density is valid by the same formula P1−n1=(H_A n1−1)/n≥0 (upper immediate), and new H_B1=(Q/n−1)n1+1/n is positive integer≥1; H_A unchanged. Thus the residual has T1=1 gates and smaller width. If e=C=1, residual e1=0 uses the perfect theorem; otherwise use the T1 induction. No lower expected state is incorrectly combined with upper: the removed strip is full and residual owner state is also upper/perfect and full after induction, so the actual parent is full.

This induction on n+m proves all the stated upper slacks e=0,...,C. In particular the true one-unit near-upper rank is established for arbitrary widths with these core/gate assumptions. We do not claim e>C, arbitrary C>2, noncentral parent boundary cases, or automatic global pure rank; multiple-owner and true parent integration remain their respective exact tasks. No Lean verification or novelty assertion.
