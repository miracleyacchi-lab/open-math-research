# Explicit physical slot allocation and same-direction bundles for arbitrary marked rectangular ranks

2027-01-01 JST. General candidate rank lower bounds and new explicit no-defect sufficient gates beyond one-label-per-free-slot. Uses actual pure spanning, exact local core matrix rank and elementary tangent projection. No assumption that all marked problems expected; failed integer conditions not defects. No recalc of accepted prior theorem, no Lean/H3, no numerical sweep.

## 1. Exact supported-primary coordinate split (actual lower bound globally)

Format primary axis dim c>=1, core tensor W dimensions d_j (j=1..k), P=prod d_j,G=Σ(d_j−1). t ordinary tangent labels, w primary-axis radial aux, a_j other-axis aux, n=t+w, r=(P−n)_+. Partition t and each a_j arbitrarily among c primary coordinate slots, nonnegative integers t_i,a_{j,i} with prescribed sums. Specialize primary factor of every ordinary and other-axis aux label assigned slot i to its basis line e_i. Primary-direction aux remain full primary fibers at their freely chosen actual pure cores. 
The literal total tangent/aux span is direct sum across these coordinate slots: the primary full arm of EVERY ordinary and primary-direction aux splits freely into all coordinates with its same core pure; each ordinary core tangent and each other-axis auxiliary fiber remains in its assigned slot. At slot i, actual core span consists of t_i ordinary core tangents and a_{j,i} full core-axis fibers, plus n−t_i other radial pure products (ordinary assigned other slots and all w primary aux). Own t_i radial cores already contained in own tangent. If ρ_i denotes independently proven true generic dimension of the local marked core problem with t_i ordinary and a_{j,i} aux (NO additional pure radial marks), then each extra pure radial mark is freely generic in this core problem. Its projected pure image on quotient by true local marked span spans that quotient as products vary (pure tensors span whole W). Thus n−t_i generic extra products add exactly min(n−t_i,P−ρ_i) dimensions: true rank min(P,ρ_i+n−t_i). Justify same physical labels: for each slot separately this exact rank chart is nonempty open on full common pure-core labelled parameter product (other radial labels generic independent of that slot's own+aux test factors; physical identities preserved). Finite open intersection across slots gives simultaneous actual supported-primary tuple, no different incompatible global radial data. Thus original unrestrained generic rank at least
  Σ_i min(P,ρ_i+n−t_i),
exact supported-family dimension. If lower equals known actual upper or raw/ambient parameter upper, equality proven. Otherwise only a valid lower, not a defect. This is explicit physical width1 split consumer of existing local ranks, not new assumption about arbitrary core rank.

Threefactor explicit case: core dims B,C, own ordinary count t_i, B-direction aux b_i,C-direction aux c_i. Exact true generic matrix core span rank
  ρ_i=BC−(B−t_i−c_i)_+(C−t_i−b_i)_+
because matrix tangents and full row/col fibers give sum B⊗Z+Y⊗C of generic dims of fixed factor spans, quotient (B/Y)⊗(C/Z). Hence for ANY prescribed allocations, true lower
  c BC−Σ_i [ (B−t_i−c_i)_+(C−t_i−b_i)_+ −(n−t_i) ]_+ .
This uses exact core ranks, may include actual local deficiencies. It is a usable explicit arithmetic candidate (optimize over allocations, no requirement to enumerate all). In untruncated core cell with y=t_i+c_i,z=t_i+b_i, row/col overlap loss relative raw owner budget exactly yz−t_i=t_i(t_i−1)+t_i(b_i+c_i)+b_i c_i. This explains why putting multiple ordinary or mixed matrix-direction aux into one coordinate slot is often not raw independent. The above lower may fail to reach true maximum, so unsupported counts remain unknown.

## 2. Free same-direction bundled slots exact capacity

Assume n<P (if n>=P full common radial, known). If a free slot receives q labels all of ONE other core direction j and no ordinary, its span before scalar radials is V_j⊗ span{q actual generic other-core pure products}. True rank
  d_j min(q,P_j),  P_j=P/d_j.
This follows from full physical fiber definition; generic distinct pure other-core products independent until P_j (basis witness). The n actual radial scalar pure labels independent of these aux labels; generic projections to quotient span by pure-product spanning. Thus true rank after radial min(P,n+d_j min(q,P_j)). In particular q<=K_j^free=floor(r/d_j) implies raw no-loss local rank n+d_j q (r<=P ensures q<=P_j). This includes multiple same-type labels and need not obey one aux per free slot of prior exact free-slot theorem.

## 3. Ordinary singleton bundled slots, core order arbitrary

Suppose slot has ONE ordinary core tangent and q additional auxiliary fibers all of same direction j. Core dims d_j and other-core product P_j, other-core dimension sum G_j=G−(d_j−1). Its j-direction shared radial span inside V_j⊗W_j is V_j⊗S_j, where S_j from ordinary's other-core pure p plus q actual generic more pure other-core points (fixed factors of aux, independent labels). If q+1<=P_j, dimS_j=q+1 on generic open. Remaining true ordinary core arms are x_j⊗T_p where T_p affine Segre tangent of other core (dim G_j+1), containing p. In quotient by V_j⊗S_j, that arm has dimension
  dim((T_p+S_j)/S_j) = min(G_j,P_j−q−1)
on actual generic labels. Proof fix own p: other q pure points projected into W_j/T_p span min(q,P_j−G_j−1) by actual pure spanning. Intersect with rankS_j and nonzero x_j. Thus exact local core rank before extra scalar radials
  d_j(q+1)+min(G_j,P_j−q−1).
Other n−1 radial pure labels (own ordinary scalar already contained) are free independently generic from this slot's local labels, add through quotient as §1. If r>=G and 
  q<=K_j^ord=min(floor((r−G)/d_j), P_j−1−G_j),
then q+1<=P_j, projection untruncated, local true rank after radials is n+G+d_j q<=P, exactly raw needed. Capacities nonnegative since P_j>=1+G_j for unit-allowed Segre dims. For matrix core (one other-core factor), P_j−1−G_j=0: no extra aux raw independent with a singleton ordinary in same slot, coheres with exact matrix overlap loss.

## 4. Explicit broad sufficient inequality for true raw lower rank (any order)

If n>=P full ambient already. Else r=P−n>0. Suppose t<=c and (if t>0) r>=G. Use t singleton ordinary slots; designate any of them for at most one auxiliary direction j. Let o_j nonnegative integer counts of designated ordinary slots, Σ_j o_j<=t. They can absorb up to o_j K_j^ord labels of type j; use up to min(a_j,that capacity) physically, distributing integer counts <=K_ord per slot (can leave some slots empty of aux). Remaining
   a'_j=(a_j−o_j K_j^ord)_+.
Each free slot assigned only one direction j with <=K_j^free labels. Sufficient condition
   ∃ nonnegative integers o_j with Σ o_j<=t and
       Σ_j ceil(a'_j/K_j^free) <= c−t.
Convention: a'_j=0 contributes0 even if capacity0; a'_j>0 when capacity0 impossible. (When t=0 no K_ord needed, all o_j=0.) This is explicit finite integer gate, not a global rank prediction. 
Proof make that allocation; ordinary slots satisfy true n+G+d_j q by §3 (or empty auxiliary ordinary slot rank n+G from one core tangent and n−1 scalar labels); free slots satisfy actual n+d_j q by §2, unused slots only generic scalar span n. Actual slot rank properties each nonempty open on SAME physical labelled core product; common intersection, supported-primary direct sum in §1. Total actual rank equals c n+tG+Σ d_j a_j =raw parameter dimension (every local true rank <=P so global <=cP). Thus unconditionally actual raw expected LOWER rank (independence), and fills at perfect equality. 
Simple subclass o_j=0: Σ ceil(a_j/floor(r/d_j))<=c−t allows bundles when previous free-slot criterion Σ a_j<=c−t fails. Eg one direction many labels and r>=2d_j, multiple same-type owner fibers per free slot, no independent projected space assumption. More general o_j improves higher-order when P_j−1−G_j>0. Failure of this gate doesn't imply defect; other core local rank theorem or actual mixed transfer needed. 

## 5. Exact defect boundary and relationship

Actual high-scalar exact theorem already handles r<=G and gives precise true raw defect comparisons in source /tmp/aop-marked-exact-defect-comparison-20270101.eaQEHf/PROOF.md SHA cf409aaf88c69bf3b19dae03b2ca6936edcf3bee6d9803d207bd4ec33af8e1b0. If r>G (integer) then r>=G+1>=d_j for every direction, so forced projection-cap losses vanish; remaining unsupported profiles need genuinely different geometric rank reasoning. This source provides sufficient no-defect gates for some of that regime, not a universal proof. 
Consumes standard actual same-sign coordinate splitting (AOP original and CP0806 physical direct contribution), exact matrix core leaf, elementary pure-span and own tangent kernel rank used in audited arbitrary-order free-slot SHA5f819420ff4763b08d10a8c503c26005283bdd4b305a718afd5876dbf579151e. The actual bundle and singleton capacity proofs explicitly derived here. No finite sweep, no broad duplicate recalculation. Independent mathematical audit requested.

