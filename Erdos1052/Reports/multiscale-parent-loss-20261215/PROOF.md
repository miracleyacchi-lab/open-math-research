# Multiscale parent losses exclude every fixed-fraction doubling escape
2026-12-15 JST. Paper-level all-size continuation of parent-class-cutoff. New conclusion: e=o(2^Y) uniformly as Y tends to infinity, with effective explicit rate e/2^Y<=73728 ln(5 log_2 Y)/log_2 Y for Y>=2^1024. Does NOT bound X absolutely; not H2 closure or Lean certification.

## 1. Exact setting and previous loss lemma
For a single-five unitary perfect n=2^a 5^e prod p, each ordinary prime has unique supply and its row p+1=2^h 5^w prod(child labels), h>=1,w>=0. Five-side forest has total heights Y=floor(X log_2 5), total w=e-X, root product (5^e+1)/2. Sort K positive marks by nondecreasing w, ties arbitrary, write d=Y-K, S_j=sum_{i<=j}w_i, T_j=S_j+d+j+5, delta_j=2T_(j-1)-T_j, eps_j=delta_j/T_(j-1). Prior parent-class-cutoff proved 4<=delta_j<T_(j-1), T_j<=2T_(j-1), e<=T_K and e<2^Y. If i<j<K are immediately consecutive in their common immediate-parent class (virtual parent shared by roots), then
 eps_i+eps_j+eps_(j+1)>=2^(-(j-i+3)).                     (1)
An event hidden behind an unselected positive ancestor at its selection j<K satisfies eps_j+eps_(j+1)>=1/8. Therefore total hidden marks <=16 E+1, E=sum eps. These lemmas hold for arbitrary branching, depth, ties, and hidden marks.

Let c=e/2^Y in (0,1), L=log_2 Y. Since T_K=(d+5)2^K prod(1-eps/2),
 c<=(d+5)2^(-d), E<=2 ln(5/c), T_j>=c 2^(d+j).          (2)
The third inequality follows from e<=T_K<=2^(K-j)T_j. A prefix endpoint U<K is called good if eps_(U+1)<=1/4. At good U with c2^(d+U)>=4,
 w_(U+1)=(1-eps_(U+1))T_U-1 >= (c/2)2^(d+U).           (3)

## 2. Protected carry estimate for ANY sorted prefix, not only full source
Cut every unselected positive mark to the constant -1 (descendants discarded). Replace each selected positive multiplier 2^h 5^w by 2^h z^w; zero-charge visible rows have multiplier 2^h. Let P_j(z)=2 prod of the resulting root polynomials. At z=5 it equals F_j, so P_j(5)=1 mod 5^(w_(j+1)) for j<K. Every coefficient of P_j is even. Its l1 norm is <=2*3^(d+j): visible row norm is bounded inductively by (2^h+1) times product of child norms <=3^h times product; evaluated child integers at 5 are odd nonzero, hence each norm >=1. Visible total height <=d+j.

Set Q(z)=P_j(z)-1 with coefficients u_i. Put m=w_(j+1), r_-1=0, r_i=(r_(i-1)-u_i)/5 for 0<=i<m. These are integers because r_i=-sum_(k<=i) u_k 5^k /5^(i+1) and Q(5)=0 mod 5^m. They are odd and nonzero because u_0 odd, all other u_i even. Also sum_(i<m)|r_i|<=||Q||/4, by summing the geometric recurrence. Split indices into runs at internal nonzero u_i (i>0); within a run with length ell, carry absolute values in reverse order have ratio 5, so sum >=(5^ell-1)/4. If s runs, by AM-GM
 m<=s log_5(1+||Q||/s).
If I_j is the number of ideals of the selected marked ancestor poset, support(P_j) <= I_j (every term corresponds to the intersection of a full ancestor-closed configuration with the marks; hidden marks can simply never occur). Then s<=1+I_j<=2I_j and log_5(1+||Q||)<=d+j+2. In particular
 w_(j+1)<=2(d+j+2) I_j.                                  (4)
Unlike a full-source carry proof, this argument needs only the prefix congruence; no limit or high-part quotient estimate is used.

## 3. Two independent ideal-count bounds for a prefix
Let r_j be the number of terminal selected marks (no proper selected marked descendant). Partition selected marks into r_j ancestor chains by assigning each to one terminal descendant of itself. If the chain sizes are k_t>=1, then
 I_j<=prod(1+k_t)<=2^j(3/4)^(j-r_j).                    (5)
Indeed (1+k)/2^k <=(3/4)^(k-1) for k>=1 by successive ratios. In particular j-r_j is the number of nonterminal selected marks.

If a selected positive parent owns s_v selected terminal direct children, then among its own bit and these child bits an ideal permits at most 1+2^s_v choices, a fraction (1+2^(-s_v))/2 of all choices. Such stars for distinct selected parents are disjoint whenever their listed children are selected terminal marks (their parents are nonterminal, and children have unique parent). Therefore for any h such parents
 I_j <= 2^(j-h) prod_v (1+2^(-s_v)).                     (6)
This does not assume the actual forest is a star forest or that unselected marks are absent.

## 4. Explicit uniform multiscale estimate
Claim: for Y>=2^1024,
 e/2^Y <= 73728 ln(5 log_2 Y)/log_2 Y.                    (7)
If c<=1/L, immediate. Assume c>1/L; set b=log_2 L. From (2), d<=2b+8: for integer d>=8, d+5<=2^(d/2) and hence c<=2^(-d/2). Hidden marks <=32 ln(5L)+1.

Consider dyadic prefix endpoint U=2^x with integer x in [ceil(L/2),floor(L-1)]. Since d<=2b+8, U<=Y/2<=K-1, all are valid endpoints. If good, (3) applies (c2^U>=4), U>=d+2, and (4) gives
 I_U >= c 2^(d+U)/(8U).                                 (8)
In combination with (5), B=U-r_U<=3(x+b+3)<=4x since log_2(4/3)>1/3, b<=1+log_2 x and x>=512.
Let g_U be the number of immediate-parent classes represented among first U marks. A class parent is either a selected positive nonterminal (<=B), a zero-charge vertex (<=d), the virtual parent (<=1), or an unselected positive vertex whose selected child was hidden when selected (<=total hidden). Thus
 g_U<= B+d+1+32 ln(5L)+1<=40 x.
For the last bound use L<=2x, d<=10+2log_2 x, and ln(10x)<=x for x>=512.

Define a high class to have at least x^2 selected marks. All other classes together have <=40x^3 marks. No unselected positive parent is high, since its selected children are hidden and total hidden <=32 ln(10x)+1<x^2. A high selected positive parent has at least x^2-B>=2x selected terminal direct children. Apply (6) to h such parents. Since h<=U=2^x, prod(1+2^(-s_v))<=exp(2^(-x))<=2, giving
 I_U<=2^(U-h+1), h<= log_2 U + log_2(1/c)-d+4
by (8). High classes with zero-charge or virtual parents number at most d+1. Their inclusion cancels the -d in the last bound. Hence total high class count G satisfies
 G<= x+log_2(1/c)+5.                                   (9)

Consider events j=U/2+1,...,U. Discard low classes and the first occurrence of each high class in this interval. The remaining n repeated events have their preceding class mark i within the SAME interval; i,j are consecutive within the full sorted class. We have
 n>=U/2-40x^3-40x>=U/2-80x^3>=U/4.
Also sum(j-i)<=G U/2 by telescoping across each high class. Using (1), each epsilon counted at most 3 times, convexity, and G<=40x,
 sum_(k=U/2+1)^(U+1) eps_k >= (n/24)2^(-G U/(2n))
 >= (U/96)2^(-G-1) >= c/6144.                         (10)
Indeed G U/(2n)-G<=12800 x^4/U<=1 for x>=512 (the inequality holds at 512 and 2^x/x^4 increases for integer x>=512). The last inequality uses (9). All prerequisites hold at x=512 and continue monotonically; see checker for simplified endpoint inequalities. No assumption about how parent classes grow between scales is made.

There are at least L/2-2 dyadic endpoints in the stipulated range. By (2) there are at most 4E<=8 ln(5L) bad endpoints because their distinct eps_(U+1)>1/4. Thus at least L/3 are good, since L/6-2>=8 ln(5L) for L>=1024 (true at 1024, derivative positive). The intervals [U/2+1,U+1] overlap at most twice, hence (10) implies
 (L/3)c/6144 <= 2E <= 4 ln(5/c) <= 4 ln(5L).
This is (7), with constant 73728. In particular e=o(2^Y) uniformly (and e=O(2^Y ln ln Y/ln Y)). An arbitrarily small positive c fixed in advance eventually contradicts (7).

## 5. Significance and limitation
Previous parent-class and projected-width results allowed near-extremal sequences with g~log Y and all but logarithmically many positive vertices terminal. The prefix congruence and independent star constraints force a positive loss at *each* of logarithmically many dyadic scales, incompatible with a fixed fraction of 2^Y. This excludes that escape regime even when the number of roots, width, charges, degree, and exponent parameters are unrestricted.

The new upper bound still tends to infinity; e>=X and Y=floor(X log_2 5) are consistent with arbitrarily large X under it. No claim of absolute X, a, or e bound or mathematical novelty beyond the cited project work. No Lean proof. Regression controls test exact prefix residues, carry integrality and ideal counts, and constants, not actual H2 existence or nonexistence.

## Sources
- Previous parent-class loss: https://github.com/miracleyacchi-lab/open-math-research/tree/ad490d02b9b47474e8412ca3a85584f38598bc6b/Erdos1052/Reports/parent-class-cutoff-20261215
- Previous marked-poset support bound: https://github.com/miracleyacchi-lab/open-math-research/tree/b9173bc4126155df97d209e7a6ab4d565941b3e7/Erdos1052/Reports/projected-marked-carry-20261215
