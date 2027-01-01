# Symbolic matrix StrongQFrame: full skew base and larger q up to G−2

2027-01-01 JST. Immutable addendum to SYMBOLIC-Q-BASE.md SHA dd5346cc3a58a82227bb8274323aebb31e6c1620f76ff02c3974b143248eefda. Extends the actual cell-relation witness to all unequal widths in 2q+2≤H≤3q, then same previously proved one-step central graph enlargement. No new tensor computations; independent math audit requested.

## 1. Exact statement

For ANY matrix core vector dimensions A,B≥3, integer 3≤q≤G−2 where G=A+B−2, put H=G+q,n=AB−H. Then generic n genuine pure core labels have independent radials, actual normal q-planes, and StrongQFrame: every floor(H/q) of them direct, every ceil(H/q) span. In particular when H divisible by q actual fixed-n all-C marked theorem via coordinate grouping. This is only strong subset property outside actual packet consumer guards, not arbitrary nondivisible Gale expected rank.

## 2. Direct symbolic base at 2q+2≤H≤3q (equivalently q+4≤A+B≤2q+2)

Choose actual coordinate bases and selected first three labels (e_i⊗f_i), i=1,2,3. As in original symbolic source, an actual relation F_1+F_2+F_3=0 among their conormal spaces has coefficient vectors v_ab∈C³ sum0 per cell. Each selected tangent kills its own component in whole row and col; selected diagonal marks kill all components at their cells. Thus outside×outside dim2 per cell; exactly one selected index i gives 1D line L_i with ith component zero and sum0; both selected cells vanish. L1,L2,L3 pairwise independent as lines in common sum-zero plane. Include all (A−3)(B−3) outside×outside pure coordinate labels, killing those v.

Define a strip for each outside row a (its cells (a,1),(a,2),(a,3)), and for each outside column b (cells (1,b),(2,b),(3,b)). Number m=A+B−6. The remaining coefficient vectors are exactly one scalar per selected index in each strip; strips disjoint. Let
    D=3q−H=2q+2−(A+B).
Our hypotheses imply 0≤D≤m and m−D even (m−D=2(A+B−q−4)). Choose D distinct strips to remain unpaired, pair the other m−D strips arbitrarily. For each paired pair of strips choose DIFFERENT leftover selected indices i,j∈{1,2,3} (say 1,2). In each unpaired strip choose leftover index1. 
Include ONE pure label per strip that pairs the two nonleftover selected cells: for outside column b with leftover i, choose (e_j+e_k)⊗f_b with {j,k}={1,2,3} minus i; outside row a choose e_a⊗(f_j+f_k). Its radial vanishing imposes sum of two distinct line vectors zero, hence both zero. Exactly one scalar v per strip remains.

For each paired pair include ONE further genuine pure label to kill both leftovers:
- Two outside column strips b,b' with different leftover row indices i,j, choose (e_i+e_j)⊗(f_b+f_b'). Cross cells (j,b),(i,b') were killed by the strip-pair labels. Remaining v's lie on distinct L_i,L_j, hence both zero.
- Two outside row strips a,a' with different leftover columns i,j, choose (e_a+e_a')⊗(f_i+f_j). Analogous crossed cells previously killed.
- One outside column b leftover row i and one outside row a leftover col j, choose (e_i+e_a)⊗(f_b+f_j). Cross cells outside×outside (a,b) and selected (i,j) already zero; the two leftovers L_i,L_j die.
These are all actual pure matrix products; no overlap of leftover cells between pairs. In each unpaired strip leftover vector on L1 remains entirely unconstrained beyond its own line. Thus the FULL actual relation space among F_1,F_2,F_3 has dimension EXACTLY D: all paired leftover killed, arbitrary L1 scalar on each unpaired strip, no other constraints because every actual radial support listed. Any such residual assignment really gives matrices F_i satisfying all three literal conormal definitions: the cell patterns enforce own row/col zeros, sum0, all chosen radial labels vanish as shown. In particular every relation has F_1=0 (L1's first coordinate zero), so planes N_1 and N_2 are direct sum (a relation F_1+F_2=0 with F_3=0 would require F_1=0, then F_2=0).

Check exact true pure radial independence of the whole roster: each last pair label has a unique leftover cell of one of its two strips, absent from EVERY other radial label (strip-pair avoids its own leftover, other paired strips disjoint; cross entries in its support are nonleftover/selected/outside only). In any linear radial relation all such last label coefficients zero by these unique cells. Each strip-pair label now has unique one of its own two selected cells (other strip-pair supports disjoint across strips), so its coefficient zero. Remaining outside coordinate labels and selected diagonals have disjoint supports, independent. Count precisely
   3+(A−3)(B−3)+m+(m−D)/2
   = AB−(A+B+q−2)=n.
Thus actual S dim n, Q dim H. Each selected conormal dimension ≥q from count; sum rank =sum dims−D ≥3q−D=H, hence actual sum exactly H and each dim exactly q. For H<3q in this interval, floor(H/q)=2 and ceil=3, selected pair direct as above and selected triple spans. At H=3q D=0 every selected relation zero, three direct basis. Thus desired strong witness. As before each other owner has generic true normal dim q by pure-span argument modulo its own core tangent, nonempty rank opens meet on actual labelled product, relabel gives every needed subset. No actual rank extrapolation based on finite seeds.

## 3. H>3q extension from skew base

If A+B>2q+2 and A,B≥3, choose integers 3≤A0≤A,3≤B0≤B with A0+B0=2q+2 (possible since 2q+2≥8 and A+B greater). At this actual base H0=3q formula above D=0. Number n0=A0 B0−3q≥3(2q−1)−3q=3q−3≥6 because product at fixed sum with min3 is smallest at endpoint. Hence n0≥floor(H0/q)+1=4. The same actual one-coordinate sole-pole enlargement (proved in ADDENDUM-Q3-RESTORATION) repeatedly increases actual A or B from base to target, keeping other width≥3. Each increase H→H+1 and n→n+(other width−1), guard n≥floor(H/q)+1 persists as n grows by at least2 and floor increases at most1. Therefore strong frame at target. This covers all q≤G−2: either H≤3q base above or H>3q symbolic enlargement. Matrix q=2 already separate; do not extrapolate to q=G−1 where pairwise directness may be false (generic matrix two-owner tangent intersection gives additional constraints). No full AOP claim.

## 4. Consequence for exact packet guard and improved shape corridor

UNIFORM-Q-PACKET-CONSUMER.md SHA38f0be5f5dc6e8fbe97a009ec01436cc0f1c858b905a620437357bceec37b10e only needs actual StrongQFrame at predecessor and target. Replace its conservative B0≥q+1 and min≥q+1 by B0≥3,A≥3 and q≤G0−2 (with old H0=q(s−1) divisible q, so H0≥3q suffices), same physical A≥q+r+2 and n0≥q s+r guard unchanged. All pole chart/actual eval arguments identical; V is pure full vector space and old frame property now proved with these broader shapes. 
For sorted a,b≥4, set
   Qnew=max(2,min(floor((a−1)/2),floor((b−4)/2))).
For each integer 3≤q≤Qnew and r=H mod q>0, A=a≥2q+1, B0=b−(q+r)≥2q+4−(2q−1)=5. H=A+B+q−2≥(2q+1)+(2q+4)+q−2=5q+3, so s≥5, H0=q(s−1)≥4q ⇒ q≤G0−2. Exact remaining guard:
   n0−H=(A−2)(B0−2)−2q−(q+r)
        ≥(2q−1)·3−(4q−1)=2q−2>0.
All actual packet finite conditions therefore met for EVERY q in interval. Divisible case simply StrongQFrame. Combine Qnew with previous conservative Qold of VARIABLE-Q-CORRIDOR.md (Qold=2 at (7,9), else max(2,min(floor((a−1)/2),floor(b/3)))) by Q=max(Qold,Qnew); no gap since both prove every integer q≤their Q. Thus balanced actual all-rank strip c≥ceil((σ−Q)G/(G+Q)), c<σ (same exact literal arithmetic consumer), now Q within O(1) of a/2 even when b≈a. This remains conditional on independent acceptance of arbitrary-q packet and new symbolic strong proof. No new PAPER upper, no finite sweeps.

Broader strong q beyond Q interval may still yield exact fixed-n rank for divisible H; don't infer arbitrary nondivisible rank solely from strong subset sums. This addendum supplies true expanded frame and exact packet guard consumers, not all AOP.

