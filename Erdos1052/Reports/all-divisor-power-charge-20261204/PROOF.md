# All-divisor high-base packing and power growth of five-source charge (2026-12-04)

Status: new paper proof, exact arithmetic regression, not Lean-checked. Original H2 remains open. No change of target or official submission.

## 1. Exact hypotheses and notation

Let ell be a fixed odd prime, a,e>=1, and P a finite set of distinct primes other than 2,ell. Assume the exact balance
(2^a+1)(ell^e+1) prod_{p in P}(p+1) = 2^(a+1) ell^e prod_{p in P}p. (E)
This is the one-repeated-odd-prime setting; ell=5 and the additional parent assumptions give the original H2 domain. No bound on multiplicity, number of leaves, or parity of e is imposed here. Write e=b*u with b=2^v2(e), u odd, t=tau(u), and Q_d=Phi_{2d}(ell^b) for d|u. Product Q_d=ell^e+1.

Each ordinary prime has exactly one incoming occurrence on the LHS of E, by its valuation on the RHS. Every ordinary child of p is strictly smaller than p because it is an odd prime dividing the even number p+1. Thus the ordinary primes are partitioned into descendant forests from the binary source and individual Q_d. Let S_d be the forest of Q_d, c_d=v2(Q_d)+sum_{p in S_d} v2(p+1), h_d=sum_{p in S_d} v_ell(p+1), and F_d=prod_{p in S_d}(p+1)/p. Cancel the ordinary factors to obtain Q_d F_d=2^c_d ell^h_d. Let H=sum_d c_d. E implies H<=a+1; also F_d>=1 and prod_d F_d<=prod_{p in P}(1+1/p)=2/[(1+2^-a)(1+ell^-e)]<2. The same budget holds for every collection of disjoint groups of packets, with c,h additive and F multiplicative.

## 2. Normalized cyclotomic factors and pairing

For odd d and positive b, put R=rad(d), m=b*d/R and D=b*phi(d)=m*phi(R). Möbius inversion gives
f=Phi_{2d}(ell^b)/ell^D=prod_{v|R}(1+ell^(-m v))^mu(R/v).
For x=ell^-m<=1/3, the sum of the absolute terms x^v is bounded by s=x/(1-x^2)<=3/8 and s<=9x/8. Products with either sign of exponent lie between 1-s and 1/(1-s): use prod(1-x_i)>=1-s and 1/(1+x_i)>=1-x_i, including for the inverse. Hence 5/8<=f<=8/5, |f-1|<=s/(1-s)<=9x/5<2 ell^-m. In particular Q_d>1. Since ell does not divide Q_d, either 2 divides it or an ordinary prime root exists, so c_d>=1.

For odd prime q not dividing d, pairing the terms of the Möbius product gives
Phi_{2d}(x) Phi_{2dq}(x)=Phi_{2d}(x^q).
Thus Q_d Q_{dq} is itself a normalized cyclotomic factor with effective m=b*q*d/rad(d) and total degree D=b*q*phi(d). Groups of one or two packets obey the same normalization and the same cancellation relation. Writing T=fF=2^c/ell^z, z=D-h, we have 5/8<=T<16/5, c>=1. If z<0 then T>=6; if z>c then T<=2/9. Both contradict the interval. Therefore 0<=z<=c and T!=1 by unique factorization.

## 3. New packing lemma: ALL divisors, including repeated prime factors

Assume t>=2^16, put L=floor(log2 t). There are at least t/2 disjoint groups of one or two original packets, each with effective m>=L.

If the largest prime q dividing u is >=L, write u=q^j v, q not dividing v. For each d|v use the pair (d,dq) and the singleton packets d*q^i, 2<=i<=j. These groups partition all divisors; count j*tau(v)>=t/2, and each effective m>=q>=L.

Otherwise all r=omega(u) prime factors are odd and <L, so r<=L/2. For a fixed integer m=b*d/rad(d), the nonzero exponents of m/b determine precisely the exponents >=2 of d. All other exponents can only be 0 or 1. Consequently at most 2^r divisors d have a given m. At most (L-1)*2^r<L*2^(L/2)<=2^(L-1)<=t/2 divisors have m<L; the middle inequality holds for L>=16 (equivalent to 4L^2<=2^L, preserved by induction). Keep every remaining singleton. This proves the lemma without assuming squarefreeness.

For each retained group, |f-1|<2 ell^-m<=2*2^-L<4/t.

## 4. General gap-to-charge transfer

Let integer w>=1 and 0<g<=1 be a lower bound for |T-1| on all groups with c<=w. Suppose t>=16/g. Then |f-1|<g/4. Since F>=1, T>=f; the alternative T<=1-g is impossible. Hence T>=1+g, and F-1=(T-f)/f>(3g/4)/(1+g/4)>=3g/5>g/2. For disjoint groups sum(F-1)<=prod F-1<1. Thus fewer than 2/g<=t/8 retained groups have c<=w. At least t/4 retained groups have c>=w+1, and
H >= (t/4)(w+1). (G)

## 5. Elementary explicit theorem (uniform over odd primes ell)

For T=2^c/ell^z !=1 and c<=w: if T>1, denominator < numerator<=2^w, so gap >=2^-w. If T<1, denominator >=2^c+1, so gap >=1/(2^c+1)>2^(-w-1). Take g=2^(-w-1), w=L-5>=1. Then t>=2^L=16/g. By (G),
a+1 >= H >= (t/4)(L-4) >= (t/4)(log2 t-5), t>=65536.
This strengthens the all-divisor superlinear estimate without any external theorem.

## 6. Power theorem for ell=5, using the published 2019 linear-form bound

Luchin, Salikhov and Zolotukhina, Chebyshevskii Sbornik 20(4) (2019), 226-235, Theorem 1, https://www.mathnet.ru/eng/cheb846, DOI 10.22405/2226-8383-2019-20-4-226-235, prove the lower bound H0-dependent |p+q1 ln 2+q2 ln 3+q3 ln 5| > H^(-gamma), gamma=14.5640221, H=max(|q1|,|q2|,|q3|) sufficiently large. Apply with p=q2=0, q1=c, q3=-z; H=c since 0<=z<=c. The finitely many small c,z have nonzero log by unique factorization. Therefore uniformly for all 1<=c<=w, 0<=z<=c, |ln T|>=w^-gamma when w is sufficiently large. As T>=5/8, the mean value inequality gives |T-1|>=min(T,1)|ln T|>=(1/2)w^-gamma.

Choose g=(1/2)w^-gamma, w=floor((t/32)^(1/gamma)). Then t>=16/g. By (G),
H >= (t/4)(w+1) > (1/4)32^(-1/gamma)t^(1+1/gamma) >= (1/8)t^(1+1/gamma)
for all sufficiently large t, since gamma>5. Exponent 1+1/gamma=1.0686623511783877... . This is an unconditional asymptotic estimate, not an explicit numerical onset; we have not extracted the threshold H0 from the paper.

## 7. Fully explicit but weaker power theorem via Matveev

For ell=5, t_logs=2, degree D_field=1, A1=1,A2=2,B=w in the usual positive-real rational version of Matveev's theorem, the coefficient 1.4*30^5*2^4.5*2<2^32. For z>=1 this gives |T-1|>exp[-K(1+ln w)]>(4w)^(-K), K=2^32. z=0 is trivial. Reference: E.M. Matveev (2000), DOI 10.1070/IM2000v064n06ABEH000314; the stated explicit form is reproduced in Bravo and Herrera (2020), Theorem 3, p.24. Take t>=8^K, w=floor(t^(1/K)/8), g=(4w)^(-K). Then 16/g<=16*t/2^K<=t. By (G),
H >= t^(1+1/K)/32.
Equivalently t^(K+1)<=(32H)^K for t>=8^K. The threshold is huge but explicit.

## 8. Connection to original H2 and limitations

In ell=5 exact balance define X=v5(2^a+1)+sum_{p in binary forest}v5(p+1). Then 0<=X<=e. By cancellation, (1+5^-e) prod_d F_d =2^H/5^X; the corresponding normalized binary source product is its reciprocal times 2 and is >1. Thus 1<2^H/5^X<2, so H=1+floor(X log2 5), H<=a+1, H<3e+1. The power theorem therefore gives both
tau(u)=O((a+1)^(gamma/(gamma+1))) and tau(u)=O((e+1)^(gamma/(gamma+1))).
No conclusion of an absolute bound on tau(u), a, e, X, or the leaf/exception counts follows. In particular large prime exponent parts with few divisors and joint growth of X and the two exponents remain. These are paper proofs, with the cited analytic estimates as external theorems, not formal Lean proofs. The original H2 target and formal reduction R2 remain unchanged.

## 9. Prior research and reproducibility

Base snapshot 22f308587c6b1fb33fbe1732eddec8a20380c678; 1766 relevant tracked files, 217 Lean and 488 Markdown; not all contents were individually re-reviewed. See AUDIT.md for actual selected review scope and incomplete archive status. In particular the pairing identity, squarefree superlinear bound and prime-power special case are not new: compare 2026-12-01 paired-packet-growth and 2026-12-03 Recovered/cyclotomic_charge. The new point is the uniform packing for all tau(u) divisors plus applying a polynomial linear-form gap.

Run python audit.py. Exact integer/rational tests (not proofs of universal assertions): 27272 counted cases, including independent large-group counting, cyclotomic pairing by exact division, normalization, gap transfer and constants. Two runs were byte-identical. Code Git blob daa357aaa5b83f8c775b8be88a409994bfb6b14e, SHA256 93720da7f3a679c07a94993061730af0a306c601c75aaad780f429643f0644c8. Previous packet-charge-distribution audit was separately replayed with exactly the recorded 6438 checks; not counted as new. Lean/lake unavailable in current container.
