# Erdős 1052 — charged Aurifeuillean half: periodic descent and three-leaf exclusion

2026-12-02 JST. M = paper theorem, C = executed exact integer certificate, P = uncompiled Lean candidate, O = open. Original H2 remains open. Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Start ledger blob a06dfa0447aac0b7880b965ac459ee53a148d35d. Read previous primitive-halves published report blob a369e420d3f7847e8016839632088ca96e6f57ec; local archive SHA256SUMS and audit.py output rechecked byte-identical. Integrated UnaryArithmetic.lean at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 (blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19) supplies the already checked no_unary_uncharged_half theorem. No new K counts. The earlier periodic quotient result concerns a single exponential numerator, whereas this proof handles the charged half with its two exponential terms and the mod-3 restriction.

## 1. Hypotheses and charge split
Assume positive a,e and exact balance

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p

with ordinary P distinct primes other than 2,5. Use complete disjoint source forests D2,D5, all ordinary factors supplied exactly once. Assume e odd, so existing results give a=2s, s odd, 5 not dividing s, v5(2^a+1)=1, and 3 is a root of D5. Every vertex other than 3 is 1 mod3, and F(P)=prod_P(1+1/p)<2. Define X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). Then 2^Y<5^X<2^(Y+1), sum_D2 v2(p+1)=a-Y, F(D5)=2^(Y+1)/(5^X(1+5^(-e))). Assume s>=7, hence m=(s-1)/2>=3. This follows for original H2 from the existing parity and minimum binary-leaf results: s=1 and 3 have at most two binary leaves, s=5 violates 5 not dividing s.

Write A_s^eps=2^s+eps*2^((s+1)/2)+1=2^(m+1)(2^m+eps)+1. The two coprime factors multiply to 2^a+1. Exactly one contains 5, to the first power; call its complete ordinary descendant forest charged, with total five-adic budget W=1+sum_charged t. The other is uncharged in the SOURCE sense (not divisible by 5); write its budget W_u=sum_uncharged t, so X=W+W_u. Both halves have nonempty forests since the factors are >25. The integrated no_unary_uncharged_half theorem rules out a one-leaf uncharged forest: a one-leaf complete forest has a single prime root and all vertices unary or leaves, satisfying that theorem's UnaryPrimeClosure interface. Thus L_uncharged>=2.

## 2. All-exponent cap for a charged one-leaf forest (M)
Assume the charged forest has one leaf. Let A=2^m+eps where eps is the charged sign. It is positive and coprime to 5: the raw half 2^(m+1)A+1 is divisible by 5. Its ordinary root p0=(2^(m+1)A+1)/5 is prime. The unique forced prime chain has p_i+1=2^h_i 5^t_i p_(i+1), terminal p_l=1. Put H_i=sum_{j<i} h_j, T_i=1+sum_{j<i}t_j, M_i=2^H_i 5^T_i, S_i=sum_{j<i} M_j. Then M_i p_i=2^(m+1)A+1+S_i and S_i<=M_i-5, since M_(i+1)>=2 M_i.

For n=m+1-H_i>0, D=5^T_i, we have

    D p_i = A 2^n + R, R=(1+S_i)/2^H_i, 0<R<D.

R is integral and R=D-x, x=A 2^n mod D in [1,D-1]. Thus p_i=ceil(A 2^n/D). If 2^n>2D then h_i=v2(R+D)<n; for 0<j<h_i the residue at n-j is (R+D)/2^j, even and strictly between 0 and D. This follows by reducing its defining congruence modulo odd D. Consequently no exponent with odd residual can be skipped in a high step, including at a charge transition.

Let chi5(x)=1 if x mod5 is 1 or 4, -1 otherwise for units mod5. At the initial n=m+1 the raw half is 5p0 and p0=1 mod3, so A2^n=1 mod3. Its residue x mod5 is 4, so chi5(x)=1. On changing n by one, both A2^n mod3 and chi5(x) change sign (2 is nonsquare mod5). Therefore for every high state with T>=1,

    A2^n == chi5(x) (mod3).

In particular A is nonzero modulo 3. A prime vertex requires R odd (x even) and p_i=1 mod3, hence x==chi5(x) (mod3). Define a bad residue x in the units mod D by x even and x not congruent chi5(x) mod3. Such an exponent cannot be visited as a prime nor skipped. For T>=2 the bad set is nonempty (x=6). By LTE v5(2^(4k)-1)=1+v5(k) and ord_5(2)=4, ord_(5^T)(2)=4*5^(T-1). Multiplication by 2 cycles through all units. The phase depends on A but the largest cyclic gap g_T between successive bad positions does not. This gap is the same in reverse direction.

For T=1 use the stronger transition rule: A2^n=19 mod25 occurs once every 20 exponents (2 primitive modulo 25); there x=4,R=1,h=1 and p_i+1=(A2^n+6)/5 divisible by 5. This position cannot be skipped, and must end the T=1 block (T increases and n decreases by exactly 1). Thus that block contains at most 20 high exponents. This avoids the fact that the bad set at T=1 is empty.

For any integer W0>=W set K=bit_length(2*5^W0), so 2^n>2D for n>K. For every chain step beginning at n>K assign the interval max(K,n-h_i)<n'<=n to state T_i. These intervals partition all integers K+1..m+1: the chain strictly decreases n, and the terminal 1 cannot have n>K because D p=A2^n+R>D. T is nondecreasing, so each T receives one consecutive (possibly empty) interval. For T>=2 its length is at most g_T-1; for T=1 it is at most 20. If m+1<=K the bound is immediate. Therefore

    s <= 2[K+20+sum_(T=2)^W0(g_T-1)]-1.             (C1)

Using g_T<=4*5^(T-1) yields the explicit elementary cap, valid for every W0>=1,

    s <= 2[5^W0 + K +16 - W0]-1.                     (C2)

This is a uniform upper bound for a=2s in the one-leaf charged case with W bounded, without bounding the size or number of its primes. It is not an unconditional a cap. No estimate g_T=O(T) is asserted (empirical small gaps alone do not prove it).

## 3. Nonzero five-adic budget of the uncharged half (M)
Suppose W_u=0. Its forest has only pure binary multipliers, and F_u=2^H/A_s^eps<3/2 because 3 belongs to the other source. For the plus half, 2^s<A_s^+<(4/3)2^s for s>=7. Since F_u>=1, H>=s+1, giving F_u>3/2, contradiction. For the minus half, 2^(s-1)<A_s^-<2^s, so 1<=F_u<3/2 forces H=s. Each leaf p=2^h-1 satisfies (1-2^(-h))^(-1)<=F_u=2^s/A_s^-, hence 2^(-h)<=2^(-m)-2^(-s)<2^(-m), so h>=m+1. Two such leaves have sum of h at least 2m+2>s=H, contradiction to L_uncharged>=2. Thus W_u>=1.

## 4. Exact finite classification for W<=12 (C), closing the last survivor (M/C)
The C++ program scans the full order cycles for T=2..12, both forward and independently by inverse doubling. The scans return the same 11 rows and gaps, including g_12=79. Each direction visits 244140620 residues. For W0=12, K=29 and (C1) gives s<=1075. Python enumerates ALL 428 odd s in [7,1075] not divisible by 5, computes the exact charged root, strips powers of 2 and 5 from each successor, and either produces an explicit proper divisor, detects mod3 failure, or verifies every remaining prime by trial division. Counts: 238 mod3 failures, 189 proper-divisor failures, 1 locally valid prime chain at s=11, p=[397,199], W=3. 528 chain vertices checked. Independent verifier reconstructs the charged sign by direct divisibility and recomputes every valuation and certificate. Result JSON produced twice, byte-identical. No probable-prime acceptance.

At s=11 (a=22), complete D2 is forced by 2^22+1=5*397*2113 and the exact successor factorizations:

    397+1=2*199; 199+1=8*25;
    2113+1=2*7*151; 151+1=8*19;
    7+1=8; 19+1=4*5.

All six labels prime by trial division. Sum of binary h=13, X=4, Y=9. D5 includes 3 with h=2, and at most seven further vertices since h>=1. They are 1 mod6, exclude 7 and 19 by disjointness, and exclude 13 since 7 divides 13+1. Hence their increasing labels are at least 31,37,...,67; we do not assume those comparison labels are primes. Exact upper bound:

    F(D5)<= (4/3) prod_(i=0)^6 (32+6i)/(31+6i)
          = 211681280/136550757.

For e>=3, the required F(D5)=2^10/[5^4(1+5^(-e))] >=512/315, strictly larger. Contradiction. This eliminates the sole local survivor in H2's range e>=41.

## 5. Implications for original H2 (M/C)
For odd e and original H2, if the charged half has one leaf then W>=13. The uncharged half has at least two leaves and W_u>=1. Therefore

    L2=3 => X>=14;
    X<=13 => L2>=4.

Also L2=3 forces the charged half to have one leaf; take W0=X-1 in (C2), giving

    a <= 4[5^(X-1)+bit_length(2*5^(X-1))+17-X]-2.

In particular fixed X and L2=3 implies a uniform upper bound. This says nothing about L2>=4, unrestricted X, or even e. It is not a solution to H2 or either R2 child. The current calculation excludes the whole stated charged one-leaf, W<=12 class, not just s<=1075 guessed from experimentation. The general bound requires the proof of section 2; the finite program alone is insufficient.

## 6. Reproduction and verification status
Run bash RUN.sh (C++17 compiler, Python 3, GNU sha256sum/cmp), or manually compile periods.cpp, run forward and reverse, then python audit.py > result.json; python verify.py. All computations performed in this turn, including the full period scans, exact candidate enumeration, independent certificate checks, and primitive-halves recheck. Lean/lake were absent; Erdos1052ChargedHalf.lean includes two uncompiled arithmetic candidates, no new kernel acceptance, no new axiom audit. No lease, official submission, note/beat or problem change. Full original H2 remains O. Next consider multileaf charged components and the possibility of unbounded X; do not extrapolate the one-leaf cap to those cases.
