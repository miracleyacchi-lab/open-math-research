# Effective signed curves (2026-12-05 JST)

## Scope and normalization
For fixed rational polynomial A of degree r>=2, rational x, 0<L<=A(x)<=U fixed, c integer, m>=1, eps=+/-1, put y=2^-m. Consider A(x)=2^c(1+eps*y+y^2/2). This is the exact signed-source normalization when n=2m+1 and C prod p_i=2^n+eps*2^((n+1)/2)+1, p_i=2^H_i f_i(x), A=C prod f_i, c=n-sum H_i. The parenthesis lies in [5/8,13/8], so 8L/13<=2^c<=8U/5; finitely many c. No bounds on H_i or their differences are needed.

For each c factor F(T)=2^(1-c)A(T)-1=G(T)R(T)^2 over Q with G squarefree including scalar, R monic. Enlarge a fixed S of rational primes to contain 2, denominator primes of A,G,R and numerator primes of the leading coefficient of A. If v_l(x)<0 outside S, the leading term of A(x) uniquely has least, negative valuation, contradicting the dyadic right-hand side. Hence x is S-integral. F(x)=(y+eps)^2; R(x)!=0, z=(y+eps)/R(x) satisfies z^2=G(x). At primes outside S, v_l(z)>=0, so z also S-integral.

## Effective unit lemma
For fixed polynomial P with at least two distinct roots theta1,theta2, S-integral t, P(t) an S-unit, enlarge field/S by fixed splitting data, leading coefficient and root differences. All t-theta are S-units by factorization and nonnegative valuations. (t-theta1)/(theta2-theta1)+(theta2-t)/(theta2-theta1)=1 gives an effective h(t) bound using Gyory--Yu: h(theta1)+h(theta2-theta1)+U_S+log 2, where U_S is a computable two-unit height bound. For Laurent P with a nonzero root theta and t an S-unit, strip monomials and factor; t-theta is a unit. Enlarge S to make theta a unit. t/theta+(theta-t)/theta=1 gives h(t)<=h(theta)+U_S. All enlargements depend only on fixed data.

## Nonconstant squarefree part
d=deg G, k=deg R. For a polynomial P, C(P)=sum_i h(coeff_i)+log(deg P+1) gives h(P(t))<=deg(P)h(t)+C(P).
* d>=3: Berczes--Evertse--Gyory, Theorem 2.2, applies to squarefree G and S-integral x,z over Q. Write B=(4ds)^(212 d^4 s) Q_S^(20 d^3) exp(50 d^4 hhat), with s,Q_S,hhat as in theorem, discriminant Q=1. Then h(x),h(z)<=B, hence m log 2<= (k+1)B+C(R)+log 2 from y=zR(x)-eps.
* d=1: G=g(T-alpha); x=alpha+z^2/g. P(Z)=Z R(alpha+Z^2/g)-eps gives y=P(z). Degree 2k+1>=3, constant -eps, coefficient at degree 2k zero. A single distinct root would have to be zero by this coefficient, impossible. Apply polynomial-unit lemma and the polynomial height inequality to bound m effectively.
* d=2: split G=g(T-alpha)(T-eta), b=(alpha+eta)/2, delta=(alpha-eta)/2. With Z=z/sqrt(g), t=(x-b+Z)/delta, t^-1=(x-b-Z)/delta, both S-integral after fixed enlargement, hence t a unit. x=b+delta(t+t^-1)/2, z=sqrt(g)delta(t-t^-1)/2. The Laurent P(t)=zR(x)-eps satisfies P(t)+P(1/t)=-2eps, P(1)=-eps and is nonconstant. It cannot be a monomial, so has a nonzero root. Apply Laurent unit lemma. For nonzero Laurent coefficients p_j, m log 2<=sum_j |j| h(t)+sum_j h(p_j)+log(number of terms). Effective.

## Constant part and real-zero criterion
If G=g constant, rational z requires g a rational square. For each sign y=P(x)=+/-sqrt(g)R(x)-eps. If P has two distinct roots use the unit lemma. Otherwise P=b0(T-alpha)^k, alpha rational, and rational x exists exactly when v_l(b0) divisible by k for all l!=2, m=-v_2(b0) mod k, and b0>0 when k even. Other restrictions (range, integrality of factors, actual forests) must be checked separately. Explicit unbounded normalized example A=1+eps*T+T^2/2, x=y, c=0. Thus degree>=2 alone is insufficient.
If A has a real zero, the constant case with rational solutions is impossible: A=2^(c-1)(1+gR^2)>0 everywhere real. This yields an effective cap for every such fixed polynomial A and covers previous affine products b_i-lambda_i*T (r>=2). In particular the prior signed two-ray and many-ray qualitative finiteness become effective, with repeated roots handled. Bound on n is 2 ceil(m-bound)+1; if n>=a/D for fixed D then multiply by D to bound a.

## H2 scope
Fixed-data conditional bound only. In bounded X regime e already bounded by earlier work; arbitrary asynchronous paths, number of leaves, coefficient and degree growth remain. Unbounded X not restricted by this theorem but no forcing of fixed polynomial data proved. Original H2 unchanged and open; no new global upper bound, progress percentage or official submission. Lean module checks only three elementary arithmetic identities, not cited height theorems. Local Lean unavailable. Independent BigInt and local exact SymPy/Fraction arithmetic regression do not verify analytic theorems or actual H2 witnesses. Local full proof and full scripts are in separately provided ZIP.

## Sources
Berczes--Evertse--Gyory, Effective results for hyper- and superelliptic equations over number fields, Thm 2.2, https://arxiv.org/pdf/1301.7168#page=4 (over Q).
Evertse--Gyory, Unit equations, manuscript, Thm 4.3.1, https://math.unideb.hu/sites/default/files/upload_documents/version-210614_0.pdf#page=96 (Gyory--Yu effective two-variable theorem).
Previous correlated-rays report and shared ledger. No literature-wide priority assertion.
