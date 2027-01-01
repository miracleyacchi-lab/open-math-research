# Same physical row-Hall construction for the true lower: a two-sided prescribed-format dispatcher

Status: proposed mathematical supplement to arbitrary-d positive-shift finite-capacity upper theorem. Independent audit requested. This is a TRUE lower rank condition using independent actual tangent columns, not full span arithmetic. Together with the previously proposed upper predicates it is an exact sufficient prescribed-format all-rank dispatcher across arbitrary d≥a, without extrapolating lower from upper.

## 1. Shared hypotheses and separate rank signs

Prescribed d≥a≥3, p=a−1,b≥2,c=p(b+d+a−3)+Δ with Δ≥1, \(E_0=p(d-1),s=p(p-1),K=E_0+s,H=K+\Delta\) (H denotes dimension here), \(C=a(d+a-3)+\Delta\), \(S=ab+C\), \(r_0=dpb,\ N=dabc\). For each sign separately set
\[
 R_-=\lfloor db\Delta/S\rfloor,\qquad R_+=\lceil db\Delta/S\rceil .
\]
These give exact critical ranks r0+R_- and r0+R_+ (if perfect equal). For R_-=0 lower follows already from old perfect independence embedded to larger C factor (independent new radial columns), no star gate. For positive R for either sign strictly below \(R_0=\lceil d\Delta/a\rceil\), use balanced counts and whole-row gate of sibling:
\[
 m_u=\lfloor(u+1)R/d\rfloor-\lfloor u R/d\rfloor,~
 w_e=\sum_{j=0}^p m_{e-j},~ h_e=\Delta-w_e\ge0,\quad
 q=\max m_u+1.
\]
For R<R0 the window sum ≤Δ. Exact cluster decomposition b into q and q+1, n_max largest; require b≥3n_max, n_max Δ≤s, \((2 n_{\max}+1)\Delta\le H-\max m_u\), R≤H. At R=R0 upper use the earlier balanced-window saturation gate, lower cannot equal R0 because \(db\Delta/S<d\Delta/a\). Assign each source group with at least 2 stars one actual star-star destination e_u≠u. Let \(\iota_{ue}=1\) if \(e-u\) mod d in 1,…,p, else0. 
Raw constant-direction count in receiver e:
\[
  B_e=(H-R)m_e+\sum_{u\ne e}m_u\left[m_e+1+\iota_{ue}+(m_u-1)\mathbf1_{e=e_u}\right].
\]
Under b≥3n_max every individual time-feature width \(k_z=m_e+1+\iota+(m_u-1)\mathbf1\le2\max m_u+1<b\), or m_e for complementary H direction. So the preceding upper capacity with min(b,k) simplifies exactly to B_e, with no time-saturation issue. The sufficient same-sign tests are:
- for true lower: \(B_e\le b h_e\) in **every receiver e**;
- for true upper R<R0: \(B_e\ge b h_e\) in **every receiver e**.
Destination assignments may differ independently between the two signs; the actual witnesses need not be the same. If one sign fails its gate, leave it unresolved by this method. Sum counts agree exactly with critical room (see next section), but individual receiver inequalities, physical H realization and actual coefficient independence/span are essential. This is not a global rank proof from arithmetic alone.

## 2. Exact maximum rank of residual row evaluation matrix

Reuse the entire physical whole-row realization from sibling upper: choose one receiver for its coefficient rank witness; all b row quotient forms jointly assigned via neighborhoods \(H_i^0\), predecessor/successor clusters distinct, and all old H difference spacings physically realized in the SAME actual H labels. Source B plus assigned and unassigned final-mark ordinary-star families give independently exactly w_e b main directions in that receiver. Residual coordinate covectors L_{\ell,t}, t=1…h_e, are arbitrary generic in own-star annihilator \(W^*=(H/\langle \text{own stars}\rangle)^*\). True remaining actual C replacements, exterior, star-target and same-source star-star derivatives yield exactly the sibling variable-block matrix. Its basis in W is all independent outside-star H vectors plus H−R complementary vector directions. Each basis direction z has a variable block coupling to rows by k_z features (m_e own v rows for complementary z, or the above displayed width for z an outside star). Those feature matrices full-spark on arbitrary subsets of rows in a generic parameter open (independent actual v coefficients and rates, row normal scalings nonzero). For row subset I with t=|I|, the dual row-subspace sum dimension is
\[
 f(t)=\sum_z\min(t,k_z).
\]
Choosing the h_e residual forms per row corresponds to choosing h_e vectors generically in each respective row subspace U_l. Their exact maximum independent size is
\[
              \min(bh_e,\sum_z\min(b,k_z)). \tag{rank}
\]
We give a short argument to avoid inferring lower by reversing an upper proof. Define \(r_*=\min(bh_e,f(b))\). Add an auxiliary common dummy vector space of dimension bh_e−r_* to every U_l (direct sum); this is ONLY a linear algebra proof device, not an extra factor or tangent direction. For any subfamily of row copies supported on t distinct rows with at most h_e copies each, its enlarged subspace sum has dimension \(f(t)+bh_e-r_*\ge ht\) (write h=h_e), because \(f(t)+(b-t)h\) is concave in t and its endpoint minima \(bh,f(b)\) are both ≥r_*. Thus ordinary subspace Hall ensures bh independent representatives in the augmented space. Their projection into the actual dual space has rank at least r_* (kernel dimension at most dummy count); upper bound obvious from total selected rows and f(b). This proves (rank) exactly, including attaining it by a nonzero minor with true row evaluations. Same conclusion follows from standard independent-subspace-representative max-rank formula. As the residual covectors range freely in W* in our actual physical H realization, this is the rank of actual coefficient matrix generically under the same form-neighborhood independence opens. No dummy coefficient enters actual tensors.

For lower, every k_z≤b, B_e=Σ k_z, so \(B_e≤bh_e\) implies residual matrix full COLUMN rank, precisely all remaining directions independent (upper used same formula for all row span). For upper opposite inequality full row rank. All relevant form-rank conditions are nonempty opens (realization in common physical H as already proved); rank of every receiver can be tested separately because at coefficient limit each selected family targets one actual receiver only. Intersect same global parameter open. Thus lower main family and constants independent in the whole old quotient, not just numerical room.

Raw constant total sums exactly:
\[
 \sum_e B_e=R(H-R)+(R^2-\sum_e m_e^2)+R(d-1)+Rp+(\sum_e m_e^2-R)=R[H+d+p-2]=RC.
\]
Main B + assigned/final-mark transfer total \(\sum_e bw_e=abR\). Thus all independent when lower receiver signs hold add EXACTLY RS columns to old independent r0S. The old tangent lifts, actual main/constant columns and actual derivative normalizations, ordered ζ then η then ω then τ as sibling, yield true independent affine tangents at r0+R. This is exactly requested lower critical proof with no missing subset or hidden owner assignment. Upper at R true uses full row rank as before. If both respective sign passes, possibly with different balanced count/destination configurations and independent physical point tuples, all ranks by subset/superset monotonicity. No need same actual witnesses across different ranks.

## 3. Exact destination search and obstruction

For each receiver e compute base B_e^0 without star-star destinations. Each group u with m_u≥2 contributes a single indivisible destination weight \(m_u(m_u-1)\) to some e≠u. Thus lower predicate is a finite receiver capacity assignment with upper slack \(b h_e-B_e^0\), upper predicate a deficit cover with lower deficit \(b h_e-B_e^0\). A finite search or integer matching/packing may be used; a found exact assignment suffices, a timeout not interpreted as impossible, negative slack for lower or total shortfall for upper is a valid arithmetic failure of **this route**. Different source distributions might evade it, and genuine cross-receiver higher-order transfer remains when this same-support coefficient scheme has mixed signs. For example h_e=0 but B_e>0 at lower cannot independently lift within that receiver; it is not a defect proof (nor does global positive room repair it automatically). The full AOP assertion is not inferred.

The executable gate checker in the companion work records exact arithmetic/assignments and both critical passes/fails. Its diagnostic counts are counts of predicates, not number of independently audited theorem families or Lean/tangent checks.

