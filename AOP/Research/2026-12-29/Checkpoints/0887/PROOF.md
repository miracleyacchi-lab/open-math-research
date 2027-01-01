# Exact arbitrary-width marked base conormal with one independent owner-axis list, and small radial counts

2027-01-01 JST. New broad actual exact-rank gate for arbitrary vector width d and arbitrary high/low/middle row counts, using only independently spanned column-owner factors and sufficiently few actual radial auxiliary marks. No blanket maximal marked rank or AOP completeness claim.

## 1. Statement

Format (d,B,C), d,B,C positive. t ordinary full affine tangent marks, u A-direction (width d) auxiliary pure-core full fibers, v B-direction auxiliary fibers, w C-direction auxiliary fibers (actual generic distinct marked labels). Let m=t+w,n=t+v. The same ordinary label is row and col owner with same actual x,y,z. Suppose n<=C (or by symmetry m<=B). Define
  r=(d B−m)_+,
  a=((d−1)B−m)_+,
  b=((d−1)(B−1)−(m−1))_+  (used only if t>0, hence m>=1),
  q=C−n,
  D=q r+v a+t b.
Then true no-A-aux rank (u=0) is dBC−D for all m (including genuine defects). If 0<=u<=q, true rank is
   d B C − D + u min(d,r).
This additional contribution never exceeds D since q r>=u min(d,r). If r=0 full; if u>q generally no assertion beyond generic contribution bound <=min(D,min(d,r)u). Symmetric formula for m<=B uses swapped core factors and v,w. Where both apply they agree as exact ranks (small-u condition on chosen axis). This may be less than raw expected rank; use actual formula.

## 2. True no-radial conormal exact by direct column decomposition

Let R⊂A^*⊗B^*, R annihilates all m actual pure row-owner products x_l⊗y_l. Row constraints of ordinary tangents and C-direction fibers force conormal H∈R⊗C^*. Generic dim R=r by pure basis witnesses. n actual z_l of col owners independent generically by n<=C. Choose C basis putting these into distinct n basis coordinates (GL(C), no change in rank). H's coefficient matrix at each of the q free columns is arbitrary R. At each actual col-owner basis vector z_l, its coefficient L=H(−,z_l) is in R and must annihilate x_l identically as B-linear form by B-direction axis fiber or ordinary tangent. If l ordinary, it must also vanish at y_l for all A directions by the actual ordinary full A radial arm. 
For a B-direction auxiliary l (not an ordinary row owner), L factoring via A/<x_l> is equivalent to constraints from all m row products projected into (A/<x_l>)⊗B, of dimension (d−1)B. Condition on actual x_l fixed; other row x,y generic independently, projected pure factors generic independently up to ambient and span min(m,(d−1)B) by pure basis witness. Thus dim of allowed L exactly a. This includes d=1 with zero quotient. 
For ordinary shared label l, both contraction x_l and eval y_l require L to factor via (A/<x_l>)⊗(B/<y_l>) of dimension (d−1)(B−1). The own row product projects zero and its row constraint automatic; all other m−1 row labels project to independent generic pure products (condition x_l,y_l fixed, other labels vary freely). Thus remaining L dimension exactly b. Ordinary radial condition at l is precisely eval_y_l as used, not an extra arbitrary constraint. Full ordinary tangent decomposes into the row, col and full A radial constraints, all counted. 
For each label the generic count is proved by finite nonempty open rank in physical parameters; simultaneous by intersection in the SAME irreducible product parameter space. It is not required projections for separate labels be independent as random variables. Once independent actual z's put into basis, each constrained column L lives in its respective subspace of R but is separately variable as coefficient of H. There are no cross-column equations: row conditions hold separately in every coefficient, each actual col/radial ordinary constraint only at its own z basis. Hence conormal truly direct sum q copies R plus v copies of (possibly differing) spaces of dim a, t of dim b. Dim D stated. This is exact generic upper/lower by true rank chart.

## 3. Actual small radial addition

With u extra actual A-direction auxiliary pure pairs (y_j,z_j), conormal evaluation H(y_j,z_j)∈A^*, and H(−,z_j) for any z in R. Thus each mark adds at most min(d,r) independent conditions, regardless of constraints from others; also total <=D.
For lower rank witness when u<=q, choose each auxiliary z_j one DISTINCT free col basis vector from actual chart of §2 (not any col-owner label). Then eval at that z_j acts only on its own free R coefficient, unconstrained by other added marks. Choose generic y_j. The rank of eval_{y_j}:R→A^* is exactly min(d,r) generically, because ker corresponds to forms annihilating y_j, factoring via A⊗(B/<y_j>) dimension d(B−1), with all m actual row products projected; conditioned y_j free generic, projected row products span min(m,d(B−1)) by same pure basis argument. Thus dim ker=max(0,d(B−1)−m), difference r−ker=min(d,r). These finite rank conditions can be imposed on actual row/core labels and y_j simultaneously with §2 (nonempty opens; y_j independent from all own labels). Set actual aux z_j as basis at this chosen point, actual pure pairs. Then rank gain sum u min(d,r) direct across distinct free coefficient columns. This witness provides generic lower via nonzero actual minor; meets generic upper. Does not assume generic projections in different free columns independent beyond actual direct sum.
For all counts u>q no general exact rank from this argument (can reuse exact high-count theorem if applicable or additional genuine proof). Formula for u=0 remains exact always when n<=C. If d=1 or d2 previous exact full formulas may be stronger. 

## 4. Examples of exact scope without completion count

If neither contraction size capped (a=(d−1)B−m>=d−2, and r full dimension), D=dBC−m C−n B−t(d−2), so no-radial raw expected rank holds. If sizes capped this formula captures actual dependencies, not hidden raw assumption.
Any intermediate m>B for d>=3 with n<=C is covered for u<=C−n, even if high owner theorem predicate m>=(d−1)B fails. If all aux and ordinary counts arbitrary but one of the two core owner lists n<=C/m<=B, u=0 exact no-radial rank. Useful actual marked terminal leaf and adjacent delete/promote rank in arbitrary-axis recursion; caller must check actual rank matches needed target. No all-format closure.
Source relation: high-count arbitrary-width proof SHA12cbd4bf3f3389eb0f208bc113b4029f0ea3a9243334bbbcd5661f1c7ea5fd8c handles all u when contraction dims become zero, by stronger packing. Current projection derivation generalizes its contraction identities and treats nonzero constrained coefficient spaces; no duplication of high-count proof. CP0857 exact multiowner auxiliaries may apply on sparse low-owner gates. Elementary pure-product projection span and GL basis normalization only. No numeric sweeps, H3/Lean changes, or literature novelty claim. Independent mathematical audit requested.

