# All-length Fibonacci theorem for interval prefix-defect inequalities

2026-12-09 JST. M/C/O: elementary all-length mathematical proof, executed exact finite regressions, original H2 OPEN. Start ledger 004bb048f6c2caf8c85bdd57385d914ab2168086 (5376 lines retrieved); literal target b9ea54b770ec502f2dc5884bfa3e4178546b9985 reread. Prior interval-prefix-fibonacci-20261209/PROOF.md (blob 89b6539141b83fec86783f16b8e02521d5326467) proved the arithmetic reduction to the abstract interval system and certified lengths 1..9. Prior paired-prefix-defect and relevant earlier ledger entries compared. The new contribution is a direct two-invariant induction for EVERY length, replacing the finite LP certification. Targeted continuity review, not archive-wide independent reproof or literature-wide priority assertion.

## 1. Sharp all-length abstract theorem

Let F_0=0, F_1=1, F_(i+2)=F_(i+1)+F_i. Suppose v_0>0, and h_i,m_i,d_i>=0 for 0<=i<n, with v_(i+1)=v_i+h_i. Assume

  h_i+m_i+d_i <= v_i                                      (A)
  min_(k<=t<i) h_t <= max(d_k, sum_(k<=t<i) m_t+d_i)      (B)

for all 0<=k<i<n. Then v_n<=F_(n+2) v_0. No monotonicity assumption on h_i or m_i, no bound on n, no integrality required. In fact the bound is attained within this ABSTRACT system by h_i=F_(i+1)v_0, m_i=0, d_i=F_i v_0, v_i=F_(i+2)v_0. These rows are not asserted to come from genuine prime forests.

## 2. Proof by two simultaneous invariants

For each i including i=n define, for k<i, t_(k,i)=min_(k<=j<i) h_j and A_(k,i)=sum_(k<=j<i) m_j. Call k active at i when d_k<t_(k,i). Set

  s_i=max({0} union {t_(k,i)-A_(k,i): k active at i}).

In particular s_0=0. By (B), d_i>=s_i for i<n: whenever d_k<t_(k,i), the other argument of the maximum must be at least t_(k,i). Normalize by v_0, so that v_0=1. We prove simultaneously for all i

  v_i<=F_(i+2),       2v_i-s_i<=F_(i+3).                 (I)

Both hold at i=0. Assume through i; write v=v_i, s=s_i, h=h_i, m=m_i, d=d_i, s'=s_(i+1). By (A) and d>=s, v_(i+1)=v+h<=2v-s<=F_(i+3). It remains to prove 2(v+h)-s'<=F_(i+4).

Case 1: h>d. The one-row interval starting at i is active at i+1, so s'>=h-m. Hence 2(v+h)-s'<=2v+h+m<=3v-s<=F_(i+2)+F_(i+3)=F_(i+4).

For all other cases h<=d, hence 2h+m<=v.

Case 2: 2h<=F_(i+1). Then s'>=0 implies 2(v+h)-s'<=2F_(i+2)+F_(i+1)=F_(i+4).

Case 3: 2h>F_(i+1) but s=0. Then 2(v+h)-s'<=3v=3v-s<=F_(i+4).

Case 4: 2h>F_(i+1), s>0. Choose a maximizing active k<i, so t=t_(k,i), A=A_(k,i), s=t-A. Activity implies d_k<h_k. Using (A) at k and the earlier invariant,
  2d_k<v_k<=F_(k+2)<=F_(i+1)<2h.
Consequently the same k stays active at i+1, with minimum min(t,h) and multiplier sum A+m.

Case 4a: t<=h. Then s'>=s-m, and 2(v+h)-s'<=2v+2h+m-s<=3v-s<=F_(i+4).

Case 4b: t>h. Necessarily k=i-1. In fact if k<=i-2, (A) and earlier (I) give
  h_k<=min(v_k,v_k-s_k)<=min(v_k,F_(k+3)-v_k)<=F_(k+3)/2<=F_(i+1)/2<h,
contradicting t<=h_k. Thus t=h_(i-1), A=m_(i-1). From the prior row and its invariant,
  v+A=v_(i-1)+h_(i-1)+m_(i-1)<=2v_(i-1)-s_(i-1)<=F_(i+2).
The surviving witness has s'>=h-A-m. Therefore
  2(v+h)-s'
     <=2v+h+A+m
     =(2v-s)+(s+h+m)+A
     <=F_(i+3)+v+A
     <=F_(i+3)+F_(i+2)=F_(i+4),
using d>=s and (A). This handles nonzero old multipliers without assuming their sum is zero.

All cases establish (I) at i+1, completing the proof. Rescale by v_0. For the claimed sharpness example the row inequality is equality and (B) follows from h_k=F_(k+1)v_0<=F_i v_0=d_i when i>k. This proves sharpness for every n. No LP, branch enumeration, or unverified analytic conjecture is needed.

## 3. Application to the exact E and inherited interval reduction

E: (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod P, positive a,e, distinct ordinary primes P outside {2,5}. Let D2,D5 be the uniquely supplied complete ordinary source forests. X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1)=floor(log2(5^X)), X<=e. In one source put (beta,gamma,N,Z,B)=(2,5,a,Y,X) or (5,2,e,X,Y+1), r=|S|, T=gamma^B/beta^Z=(1+beta^-N)F(S), F(S)=prod_(p in S)(1+1/p), 1<T<2. List rows increasingly by p_i, p_i+1=M_i beta^h_i, M_i coprime beta. The earlier interval-prefix proof uses prefix z_i=Z+used own charge, Q_i=remaining cross-smooth factor times prefix root product and delta_i=Q_i-beta^z_i>0. Unique supply makes M_i|Q_i; gcd(Q_i,delta_i)=1. The recurrence and cancellation give Q_(i+1)=Q_i p_i/M_i, z_(i+1)=z_i+h_i, and at completion z=N, delta=1.

The inherited bound M_i delta_i<=4r beta^(z_i-h_i) follows from the remaining abundance tail delta_i<=2r beta^z_i/(p_i+1)+2 beta^(z_i-N). Five source discards trailing zero-own-charge rows after z first reaches N, so the correction term is <=2/5; binary when N-z_i>=2 correction <=1/2. The only binary remaining case N-z_i=1 is final h_i=1; delta_(i+1)=1 gives M_i delta_i=(Q_i+M_i)/2<=Q_i<2 beta^z_i. This covers all retained rows.

For each interval k<i the integer M_ki delta_i-(-1)^(i-k)delta_k is divisible by beta^min(z_k,h_min), M_ki=prod M_j, h_min=min h_j. Odd length is nonzero; on five side even cancellation impossible because M_k is even and divides Q_k but not delta_k. On binary side if even cancellation and M_ki>1, a prime factor of M_ki divides delta_k and a Q_j in the interval, so it must be a newly inserted prime >=2^h_min-1 (coprime initial Q_k). If M_ki=1, all interval rows are distinct Mersenne primes 2^h_j-1. Even cancellation forces z_k=h_min=h by the 2-adic valuation of their product minus 1. For h=2 the gap bound with additive 2 is trivial. For h>=3 let x=2^-h, H=sum h_j and U=prod(1-2^-h_j). Distinct odd prime exponents give x<=1-U<=4x/3, H>=2h+2, and the cancellation equation gives delta_k=(1-U)/(x(U-2^-H)), strictly between 1 and 2. Impossible. These are the inherited arithmetic cases, rechecked here without a new primality scan.

Consequently with C=max(2,ceil(log_beta(8 max(1,r)))), v_i=z_i+2C, m_i=log_beta M_i, d_i=log_beta delta_i+C, the exact source satisfies (A),(B): the nonzero congruence bounds min(z_k,h_min) by max(log_beta delta_k,sum m_j+log_beta delta_i)+log_beta 2, and the one-row bound h_min<=h_k<=z_k+log_beta(4r) removes the truncation. Zero cases have h_min<=log_beta delta_k+2. All logarithms here define nonnegative real variables, not numerical approximations used in the proof.

Applying the new all-length theorem and allowing trailing zero rows gives

  N+2C <= F_(r+2)(Z+2C).

At five source r<=Y, so C5=max(2,ceil(log5(8(Y+1)))) and

  e+2C5 <= F_(Y+2)(X+2C5).

With phi=(1+sqrt(5))/2 and log2(phi)=0.6942419136306174..., this proves e=O(X*5^[(log2 phi) X]). It strictly improves the previous nine-row asymptotic exponent log2(89)/9=0.7195259367740442... and the two-row exponent log2(3)/2. Keep the minimum with other charge-sensitive bounds; no assertion of superiority over every historical specialized bound.

Further, let the consecutive runs of positive own charge in the sorted forest have lengths ell_1,...,ell_t. Apply the all-length theorem within each run, with its actual entering v as normalization; every intervening zero-own-charge row leaves v unchanged. Then
  N+2C <= (Z+2C) prod_j F_(ell_j+2).
Use the minimum with F_(r+2)(Z+2C); this improves the previous paired-run estimate without assuming adjacency of separated positive rows. Binary at fixed e has bounded Y, C2=max(2,ceil(log2(8 max(1,|D2|)))), |D2|<=a. Thus
  |D2| >= log_phi(a)-O_e(log log(a+2)).
This is a necessary LOWER bound on vertex count, not an upper bound or fixed-e finiteness theorem.

The sharpness example has arbitrarily long abstract rows at fixed initial v_0, proving that the abstract interval inequalities alone cannot give an absolute bound on N when r is unbounded. Actual prime rows, source-root orders, and cross-source ownership impose extra conditions not captured by this example. No actual H2 counterexample is produced.

## 4. Verification and scope

Actually executed standard-library Python check.py in the current working container twice, cmp check.log replay.log succeeded. 39,450 exhaustive small abstract integer profiles; 1,000 random feasible abstract profiles of lengths 1..70; 200 exact equality profiles of lengths 1..200; one targeted old-multiplier shortening fixture. 206,895 abstract row checks and independently recomputed interval states, including all five induction cases (96,866 new witness, 99,671 small inactive, 518 no debt, 9,341 retained witness, 499 shortened witness). These overlapping counters are finite synthetic controls, not actual E solutions or proof of generality. The mathematical proof is Section2. Checker SHA256 6a1e7bf7fc3bbdb563fe53a73ddc541e7e6763b9eb79fbf2e0bd77a86fbb0720, Git blob 481c71a3ac9476296bedac5c4c67373108cf8881; stdout SHA256 94ab35c9865781af549c9d839b3150a1e2e4e898bc22afd091367df5e179dc59, Git blob ae7615a1c1064f1a14c7e25a2b31f53960a4700f.

Local lean/lake commands absent. No new Lean/kernel/axiom or official checker result. No need to rerun the old LP certificates to establish the new theorem. Original problem public status OPEN rechecked at https://www.erdosproblems.com/1052 and https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean; the outside working report https://www.erdosproblemaday.com/report/1052 is a bounded-box and fixed-component result, not finiteness of the whole class. No full historical independent reproof, worldwide priority claim, official submission, old-fork write, assignment change or completion percentage. Literal H2 and both unrestricted fixed-e and unbounded-X escape remain open.
