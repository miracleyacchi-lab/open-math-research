# Kahn permanent conjecture — research checkpoint (2026-12-18)

Status: partial mathematical arguments, not a complete proof; not Lean checked; novelty not established. Work over fields of characteristic different from 2 and 3. Choose a counterexample of least dimension across fields of the given characteristic, so extension to an algebraic closure is allowed.

## Setup
R=F[x_1,...,x_n]/(x_j^3). For invertible A, Kahn asks whether the product of its row forms is nonzero. The coefficient of x^alpha is the permanent with repeated columns divided by product alpha_j!, so this formulation is equivalent in odd characteristic.

Normalize a column of support s: L_i=x+B_i for i<=s, L_i=B_i otherwise. In the residual ring S let G=product_{i>s} B_i, W=span(B_i:i>s), K=Ann_S(G). Minimality gives G != 0 and no product of <=s-1 forms independent modulo W belongs to K. The differences B_i-B_s (i<s) are independent modulo W. Coefficient extraction gives e_{s-2}(B),e_{s-1}(B),e_s(B) in K.

## Support <=3 exclusion
For s=1,2 the highest surviving coefficient is a nonzero scalar times G, contradiction. For s=3, e_1 in K implies C=B_1+B_2+B_3 in W (by minimality). Modulo K, B_3=-B_1-B_2, hence e_2=-(B_1^2+B_1 B_2+B_2^2). Over an algebraic closure factor this as -(B_1-omega B_2)(B_1-omega^2 B_2), where omega is a primitive cube root. B_1,B_2 are independent modulo W since the differences have change-of-basis determinant 3. The two factors are independent modulo W (determinant omega-omega^2). Their product in K contradicts minimality. Thus all columns have support >=4.

## New conditional support-four exclusion
If s=4 and C=B_1+B_2+B_3+B_4 belongs to K, then C belongs to W. Modulo K put B_4=-B_1-B_2-B_3. The identity e_3=-(B_1+B_2)(B_1+B_3)(B_2+B_3) follows by expansion. The three B_i for i<=3 are independent modulo W: the differences B_i-B_4 have matrix I+ones with determinant 4. The three pair sums are independent modulo W, since their coefficient matrix has determinant -2 (up to ordering). Since e_3 belongs to K, their product belongs to K, contradicting minimality. Hence any support-four column of a minimal counterexample must have G C != 0. This does NOT exclude arbitrary support-four columns.

## Block reduction and rank condition
For P=G product_{i=1}^N(U_i+V_i)=0 with N=c+k, G a product of m-k independent forms in m residual variables, compare mixed degrees h. Let X_h and Y_h have columns respectively product_{i notin I} U_i and G product_{i in I} V_i in monomial bases, indexed by h-subsets I of [N]. Then X_h Y_h^T=0, so rank X_h+rank Y_h <= binomial(N,h). At h=1, rank Y_1>=k because Ann(G)_1 is contained in W and V_i span the quotient by W. Thus rank X_1<=c. Higher rank bounds remain open.

## Limits and references
No full proof, no formal verification. Prior conversation's universal quadratic extraction claim fails: G=x+y, Z=x-y, W=span(x+y), G Z^2=-(1/3)G(x+y)^2 in the cubic truncation. Do not use that claim.
Literature pointers (not independently rechecked in this checkpoint): https://www.openproblemgarden.org/op/the_permanent_conjecture ; https://www.preprints.org/manuscript/202603.0035 ; https://doi.org/10.1006/jcta.1998.2904 .
Next: exploit e_2,e_3,e_4 without assuming e_1 in K; general support and dense cases remain open.
