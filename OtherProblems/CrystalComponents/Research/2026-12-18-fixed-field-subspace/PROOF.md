# Fixed generation-field square-class finiteness and parabolic scan through 5000

2026-12-18 JST. Unconditional paper finiteness theorem, not a proof of the full Unique Crystal Components conjecture, not Lean certified or submitted. No priority or comprehensive novelty audit. Original: Abrate et al., https://arxiv.org/abs/1601.03081 ; open statement: https://thsis.org/problems/arxiv-1601-03081-unique-crystal-components . The qualitative theorem below is independent of all earlier numerical exclusions. The separate finite scan uses the prior square-gap and logarithmic-form proof in ../2026-12-17-fixed-fields-parabolic/PROOF.md (53cf29966f37081723ae66dedfa03aad1137eb9a), with its bound and algorithm audited. Expanded proof, actual scripts and logs: conversation artifact crystal-subspace-20261218.zip.

## 1. Theorem

Define t_0(p)=0,t_1(p)=1,t_(i+1)=(p-2)t_i-t_(i-1)+1, k=2t_i-1, N_i(p)=p*k*(k+1). Fix ANY real quadratic field K and positive squarefree integer D. There are only finitely many integer triples p>=5,i>=2,Z>=1 satisfying Q(sqrt(p(p-4)))=K and N_i(p)+1=D*Z^2. In particular D=1 implies finiteness of the q=4 collision branch in each fixed generation field, with all p,i,j varying, since N_j(4)+1=(2j(j+1)-1)^2 and N_j(4) increases strictly. This is not an exclusion or an effective height cap.

## 2. Exact identity

Set z=(p-2+sqrt(p(p-4)))/2>2. This is a totally positive algebraic integral unit of norm one, with p=(z+1)^2/z and p-4=(z-1)^2/z. By induction t_i=z*(z^(i+1)+z^(-i)-z-1)/((z+1)*(z-1)^2). For X=4t_i-1 define
 A=4z^(i+2)+4z^(1-i)-(z+1)^3=(z+1)*(z-1)^2*X,
 Xi=2sqrt(D)*sqrt(z)*(z-1)^2*Z.
From pX^2=4N_i+p and N_i+1=DZ^2 we get
 A^2-Xi^2=(z-1)^6.
Both are positive. For z>2,i>=2, 2z^(i+2)<A<5z^(i+2), because (z+1)^3<4z^3<=2z^(i+2) and 4z^(1-i)<z^(i+2). Hence 0<Xi<A and
 z^(4-i)/640 < E0=A-Xi=(z-1)^6/(A+Xi) < z^(4-i)/2.    (1)
At embeddings taking z to z^(-1), A maps to z^(-3)A, Xi to +/-z^(-3)Xi; embeddings fixing z preserve A and map Xi to +/-Xi.

## 3. Subspace theorem

By Dirichlet, z=eps^a, a>=1, for the generator eps>1 of positive norm-one units of the maximal order of K. The field L=K(sqrt(eps),sqrt(D)) is fixed and totally real. Split a by parity so all signs of conjugates of sqrt(z) and sqrt(D) are fixed. Use the number-field Subspace Theorem, Evertse--Ferretti, Ann. Math. 177 (2013), eq. (1.1), https://doi.org/10.4007/annals.2013.177.2.4 ; https://math.leidenuniv.nl/reports/files/2010-17.pdf . The number-field formulation uses normalized absolute values at each real embedding (power 1/[L:Q]). For i>=3 take the integral vector x=(Xi,z^(i+2),z^(1-i),z^3,z^2,z,1). At each real place choose six coordinate forms (last six coordinates) and L_0=4X_1+4X_2-X_3-3X_4-3X_5-X_6-s_v X_0 where s_v is the fixed sign of the image of Xi relative to the positive counterpart. The forms are independent. Product of the six unit-coordinate values over real places equals one. Exactly half the embeddings restrict to either embedding of K. Hence the normalized product of all seven forms is E0*z^(-3/2)<z^(5/2-i)/2. Every finite-place max norm equals one since the vector is integral and has coordinate 1. At the forward real places the max norm is <=5z^(i+2); at reciprocal places <=5z^(i-1). The absolute multiplicative projective height therefore satisfies H(x)<=5z^(i+1/2). Since i-5/2>=(i+1/2)/8 for i>=3 and 1/2<5^(-1/8), the product of the forms is <H(x)^(-1/8); dividing by H(x)^7 is precisely the Subspace Theorem inequality. There are finitely many proper subspaces, so any infinite family has a subsequence with a fixed nonzero relation
 c0*Xi+c1*z^(i+2)+c2*z^(1-i)+c3*z^3+c4*z^2+c5*z+c6=0.   (2)
No arithmetic-tensor comparison theorem is assumed.

## 4. Excluding infinite families

If p and i both tend to infinity, exponents i+2,3,2,1,0,1-i have fixed strict order and gaps >=1. Thus c0=0 is impossible by dominance of the largest nonzero term as z grows. If c0!=0, (2) expresses E0=A-Xi as a fixed linear combination of the six monomials. By (1) E0 tends to zero, forcing all nonnegative exponent coefficients to vanish. Thus E0=c*z^(1-i); (1) gives E0/z^(1-i)>z^3/640, contradiction.

If i fixed >=3 and p tends to infinity, the same relation must have c0!=0 because a nonzero Laurent polynomial in z has finitely many roots. Therefore Xi=Q(z) Laurent polynomial and (1) is an identity. In particular Q(z)^2=4z(z-1)^4*f_i(z+z^(-1)+2), f_i(x)=N_i(x)+1. The polynomial t_i(x) is monic degree i-1, so f_i has odd degree 2i-1, f_i(0)=1 and f_i(4)>0. Some root alpha has odd multiplicity and is not 0 or4. Both preimages under z+z^(-1)+2=alpha are nonzero, different from +/-1, and unramified. The displayed RHS has roots of odd multiplicity, impossible for a Laurent square.

If p fixed and i tends to infinity, one must use the smaller four-coordinate vector (Xi,z^i,z^(-i),1), not assume independence of the original seven coordinates for fixed z. Choose the last three coordinate forms and 4z^2 X_1+4z X_2-(z+1)^3 X_3-s_v X_0 at each place, with coefficients in fixed L. Product is again E0*z^(-3/2); height <=5z^(i+1). For sufficiently large i the same theorem applies with delta=1/8. A fixed nonzero relation must have nonzero Xi coefficient, or a nonzero Laurent polynomial in u=z^i vanishes infinitely. Express Xi=Q(u) and use (A(u)-Q(u))(A(u)+Q(u))=(z-1)^6 identically in u, A(u)=4z^2*u+4z/u-(z+1)^3. Both factors must be units in L[u,u^(-1)], hence monomials. Their sum 2A has three nonzero terms, impossible.

An infinite set with i>=3 has one of these subsequences. Finally i=2 gives D*Z^2=4p^3-10p^2+6p+1, cubic discriminant -608. Its smooth projective model has genus one; Siegel's integral point theorem gives finiteness for fixed D (Baker--Coates, https://doi.org/10.1017/S0305004100045904, introduction). The theorem follows.

## 5. Actual exact numerical extension

Separately reran the earlier complete square-gap/Matveev/continued-fraction parabolic method through p=5000, using a new per-p initial cap instead of the earlier single huge bound. The earlier bound i<2T log(64TP), T=10^15 R(R+P), R=log eps0, P=log p, eps0=A0+B0 sqrt(d) is the norm-one unit of the integer order Z[sqrt(d)] for p=d*r^2. Rechecked the real Matveev coefficient in Bugeaud--Mignotte--Siksek, Ann. Math. 163 (2006), Theorem 9.4, printed p.989, https://doi.org/10.4007/annals.2006.163.969 . The computation uses exact upper bounds Rupper=bit_length(2A0), Pupper=bit_length(p), Tupper=10^15 Rupper(Rupper+Pupper), M=2*Tupper*bit_length(64*Tupper*Pupper)+1. As eps0<2A0 this exceeds the proved i cap; no arbitrary index cutoff. All seeds in the complete continued-fraction norm - (p-4) lattice enumeration were tested. The rational-log interval reduction reports any missing certificate as unresolved, rather than treating failure as exclusion. All certificates succeeded. The code tests 4j(j+1)(j(j+1)-1) directly at any potential parabolic square.

Actual local scan: python scan_parabolic.py --pmax 5000
 square-gap finite cases 230 PASS
 squareclass_excluded=138; p_processed=4858; seed_count=22324; reduced_seeds=22324; complete_p=4858; index_checks=36792; max_i_cap=53; max_initial_cap=31653648000000000000001; square N+1 rows [(21,2,181),(300,2,10349)]; unresolved=[]; hits=[]; elapsed 23.175 seconds.
Hence no q=4 collision for p<=5000 at any indices. The two square rows have h=91,5175, neither j(j+1).

Executed check_identities.py: 29304 exact quadratic-ring diagnostics (p=5..300,i=2..100) for identities, conjugation laws and inequalities, cubic discriminant -608; PASS in 0.697 seconds. These supplement the algebraic proof only. Full actual scripts, logs and derivation of the scan's prerequisites are archived in the conversation artifact.

## 6. Limitations

The absolute Subspace Theorem of Evertse--Schlickewei (https://pub.math.leidenuniv.nl/~evertsejh/98-absolute.pdf, p.17 eq.3.7/Corollary 5) uses maxima over all extensions of each base place for EACH form. It cannot directly accept the product-over-embeddings bound established above. The reciprocal unit coordinates have product one over embeddings but separate maxima z. We have not obtained the absolute hypothesis when discriminants vary. Fixed K,D finiteness is not a bound on the fields, effective height cap, or exclusion; q=4,p>5000 and arbitrary independent field pairs remain open. No Lean run, full conjecture proof or official submission.
