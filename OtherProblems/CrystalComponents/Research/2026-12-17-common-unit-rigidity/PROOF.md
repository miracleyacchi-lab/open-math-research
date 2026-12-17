# Crystal components: common real-quadratic unit rigidity (2026-12-17 JST)

Status: unconditional paper proof of a structural subcase; not a solution of the original conjecture, not Lean verified, not an official submission or a priority claim. Same-field exclusion was mentioned as an uncertified earlier direction in ../2026-12-17/PROOF.md; this is a self-contained proof, including the smallest-unit exception. Source: Abrate et al., The Biharmonic Mean, https://arxiv.org/abs/1601.03081. Current parent and R3.H3 were checked open at https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique and https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R3.H3 . The individual alternate H2 page was inaccessible. The square-shifted-product sibling H1 was confirmed proved, https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H1 .

## Theorem

Let t_0(x)=0, t_1(x)=1, t_(i+1)(x)=(x-2)t_i(x)-t_(i-1)(x)+1, and P_i(x)=2x t_i(x)(2t_i(x)-1)-1. For every p>q>=5 and j>i>=2, if Q(sqrt(p(p-4)))=Q(sqrt(q(q-4))), then P_i(p) != P_j(q). There is no upper bound on the parameters or indices.

### 1. Exact normalized polynomial

For x>=5 let lambda=(x-2+sqrt(x(x-4)))/2, z=1/lambda. Then 0<z<1, lambda+lambda^-1=x-2, and x=lambda(1+z)^2. The recurrence, by direct substitution and the two initial values, has solution

t_i=(lambda^(i+1)+lambda^(-i)-lambda-1)/((lambda+1)(x-4))
   =lambda^(i-1)*(1-z^i)*(1-z^(i+1))/((1+z)*(1-z)^2).

Define T_i(z)=(1+z+...+z^(i-1))(1+z+...+z^i) and s_i(z)=(1+z)*z^(i-1)/2. Substituting the preceding identities gives

(P_i(x)+1)/4 = lambda^(2i-1)*R_i(z),  R_i(z)=T_i(z)*(T_i(z)-s_i(z)).

For i>=2, T_i and T_i-s_i have constant term 1 and strictly positive coefficients at each positive degree present: subtracting s_i affects only degrees i-1,i, each originally of coefficient at least 1. Consequently R_i(z)>1 and is strictly increasing in z. Also T_(i+1)>T_i and s_(i+1)=z*s_i<s_i, so R_(i+1)>R_i at every 0<z<1. Since T_i<(1-z)^(-2) and s_i>0, we obtain the exact bounds

1<R_i(z)<(1-z)^(-4).

If P_i(p)=P_j(q) for p>q>=5 and j>i>=2, then z_p<z_q and hence R_i(z_p)<R_j(z_q). In particular

1<lambda_p^(2i-1)/lambda_q^(2j-1)=R_j(z_q)/R_i(z_p)<(1-1/lambda_q)^(-4).   (1)

Taking natural logarithms gives the necessary strict interval
0<(2i-1)log(lambda_p)-(2j-1)log(lambda_q)<-4log(1-1/lambda_q)<4/(q-4).
The last inequality follows from -log(1-u)<u/(1-u), and lambda_q=q-2-1/lambda_q>q-3.

### 2. Common unit group

For integer x>=5 the discriminant x(x-4)=(x-2)^2-4 lies strictly between (x-3)^2 and (x-2)^2, so is not a square. The positive lambda_x is an algebraic integer of norm one (root of the monic polynomial X^2-(x-2)X+1).

In a common real quadratic field K the positive norm-one algebraic integer units >1 have a least element epsilon, because their traces u+1/u are integers >=3, strictly increasing in u>1. This set is nonempty since it contains lambda_p and lambda_q. Every such unit is epsilon^a for an integer a>=1: choose a so epsilon^a<=u<epsilon^(a+1), then u/epsilon^a is a positive norm-one unit in [1,epsilon), forcing equality with 1. Hence lambda_p=epsilon^a, lambda_q=epsilon^b with integers a>b>=1. The trace condition gives epsilon>=(3+sqrt(5))/2>13/5. The ratio in (1) is epsilon^h with the integer h=a(2i-1)-b(2j-1)>0.

If b>=2, (1-1/lambda_q)^(-4) <= (1-epsilon^-2)^(-4) < (169/144)^4 < 2 < epsilon. This contradicts h>=1. If the trace of epsilon is >=4, then epsilon>=2+sqrt(3)>37/10 and (1-1/lambda_q)^(-4) <= (1-1/epsilon)^(-4) < (37/27)^4 <37/10<epsilon. Again a contradiction. All inequalities are strict rational comparisons.

### 3. The exceptional smallest unit

The only case not covered above is b=1 and epsilon+1/epsilon=3; then epsilon=(3+sqrt(5))/2 and q=5. Since j>=3, monotonicity in the index yields R_j(epsilon^-1)>=R_3(epsilon^-1). Here t_3(5)=12, so (P_3(5)+1)/4=690 and R_3=690/epsilon^5. Since epsilon<21/8 and 690/(21/8)^5>11/2, R_j>11/2. Meanwhile a>=2 implies R_i(epsilon^-a)<(169/144)^4<2. Thus the ratio in (1) exceeds 11/4>epsilon. On the other hand it is strictly less than (1-epsilon^-1)^(-4)=epsilon^2, using epsilon^2-3epsilon+1=0. We obtain epsilon<epsilon^h<epsilon^2, impossible for integer h. This completes the theorem.

## Consequences and remaining gap

Every collision with both parameters >=5 has distinct quadratic fields, equivalently the product p(p-4)q(q-4) is not a perfect square. This is stronger than merely excluding an exact relation lambda_p^r=lambda_q^s for the two displayed exponents: the units cannot be multiplicatively dependent at all. The theorem also supplies the strict logarithmic interval (1) for all parameters p>q>=5, including distinct fields.

For q=4, the recurrence degenerates to t_j=j(j+1)/2 and the unit is 1; that branch is not covered. In the distinct-field case the two logarithms are incommensurable but can approximate each other, and (1) by itself does not contradict the existence of integer exponents. The earlier arbitrary-index bounds in ../2026-12-17-gap-transport/PROOF.md and ../2026-12-17-reduced-quotient/PROOF.md still apply, but no absolute bound follows. No claim of complete proof, Lean verification, exhaustive literature audit, or submission.
