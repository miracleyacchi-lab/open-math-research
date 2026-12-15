# RECT-H3: primal crossing cycles at arbitrary occupancy and shared-star routing

2026-12-15 JST. Continuation of h3_pair_cycle/PROOF.md and h3_critical_lines/PROOF.md. We switch from the G coefficient rows to the actual third tensor factor. The uniform theorem and the nonuniform triangular routing proof are independent of former finite determinant seeds. This is partial progress, NOT unrestricted H3. Original target is Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.

## 1. Exact conormal framework

Let a,b>=4, third dimension c>=2 (mixed theorem can also use c=1 where no cycle is claimed), R genuine radial pairs, m<=R owners, E=ab-R>=0, L=a+b-2. W is the annihilator of the R rank-one pairs. K_i consists of forms in W vanishing on x_i times the full B and the full A times y_i. On the generic open W has dimension E, K_i has dimension [E-L]_+. Proof: after quotienting by the owner's two directions, only R-1 freely generic projected scalar pair evaluations remain, independent up to quotient dimension by coordinate products. Simultaneously for k distinct owners, their intersection has dimension
    [(a-k)_+(b-k)_+-(R-k)]_+.
This follows in precisely the same way after quotienting by their spans. For k<=min(a,b), write this as d(k)=[E-kL+k(k-1)]_+.

The actual conormal is the kernel of
    M_z: Hom(C,W) -> direct_sum_(i<=m) W/K_i,
    F -> (F(z_i) mod K_i)_i.
The other R-m radial labels are genuine scalar pair conditions, but no restriction F(z_i) in K_i is imposed for them. This is the actual mixed tangent problem with R third-direction arms and m owners; it is not a substitution of abstract independently generic subspaces. If E<=L and m>=c, K_i=0 and generic z_i span C, so full rank follows immediately. For E>=L, dim W/K_i=L and the universal lower bound on kernel is [c E-m L]_+.

## 2. The crossing quotient and genuine first-order correction

Partition m owners into c groups I_j of sizes t_j>=1, t_j<=min(a,b). Specialize actual z_i=e_j for i in I_j. Then the initial kernel is direct sum D_j where D_j=intersection_(i in I_j) K_i has dimension d(t_j). The image of the j-th source row consists of common restriction vectors (F_j mod K_i)_(i in I_j).

For each ordered distinct pair i,l in I_j, there is a linear functional on the product W/K_i x W/K_l given by
    (w_i,w_l) -> w_i(x_i,y_l)-w_l(x_i,y_l).
Each evaluation is well-defined because x_i is annihilated by K_i and y_l by K_l. It kills the initial restriction image. Thus it defines a genuine cokernel functional, without making a claim that it exhausts the cokernel. Perturb actual third factors
    z_i = e_j+eps lambda_i e_sigma(j)
with different scalars lambda_i within each group. On an initial kernel tuple F_j in D_j, the crossed quotient functional of the derivative is
    (lambda_i-lambda_l) F_sigma(j)(x_i,y_l).
If sigma is a fixed-point-free permutation of the groups, each sender is tested only in its distinct target group.

**Uniform local cross rank.** For source group of size s, receiver group size t with disjoint labels and s+t<=min(a,b), the t(t-1) cross tests on D_source have generic rank min(d(s),t(t-1)). In the quotient by the sender's s directions on each axis, the t projected receiver x and y directions are generically independent. Thus all t^2 receiver products, including their t radial diagonals, are independent in that quotient. All other R-s-t projected radial pairs are freely generic while these fixed products remain independent. Their span adds up to maximal dimension, so the added t(t-1) cross tests have exactly the stated rank. This remains valid at saturation. Since d(s)>0 whenever the test is nontrivial, there is no hidden assumption about projecting more scalar conditions than the quotient contains. Finite intersection of all nonempty actual-pair rank opens simultaneously guarantees every sender-receiver test.

First-order rank fact: if M(eps)=M0+eps M1, its generic rank is at least rank M0 plus the rank of the induced map from ker M0 to coker M0. Choose bases for an identity maximal block of M0 and use the corresponding determinant expansion: a nonzero r-minor of the lower-right first-order block makes the (rank M0+r)-minor's coefficient of eps^r nonzero. Finite nonzero eps therefore suffices. The crossed functionals above are in the true cokernel, so their rank on the initial kernel is a lower bound for the induced map rank.

It follows for arbitrary t_j and any fixed-point-free permutation sigma with t_j+t_sigma(j)<=min(a,b) that
    corank <= sum_s [d(t_s)-t_receiver(s)(t_receiver(s)-1)]_+. (1)

## 3. Exact uniform-occupancy theorem, every integer occupancy

**Theorem A.** Suppose c>=2, k>=1, 2k<=min(a,b), kc<=R and there are m=kc participating owners. For every E=ab-R (no restriction on defect, parity, divisibility of E or parameter upper bounds), the exact generic conormal dimension equals
    corank = c [E-k L]_+.                            (2)

Proof if E<=L is elementary as above. If E>L and k=1, generic z are independent and the kernel consists of c independent K_i, giving (2). For k>=2, all groups have size k. Use one cycle and the cross rank from Section 2. The initial kernel dimension c d(k) decreases by c min(d(k),k(k-1)), giving corank <= c [E-kL]_+. This equals the universal dimension lower bound [cE-mL]_+, proving equality. QED.

The mixed theorem also gives exact full span with any m>=kc whenever E<=kL, since imposing remaining owner constraints cannot create a kernel. More generally the same prefix implies
    corank <= c [E-k L]_+ whenever m>=kc.            (3)
All R radial conditions, including those of the additional owners, are retained throughout. One must NOT drop the extra radial equations along with their other tangent arms.

Notice that the Gale width here is e=m-c=(k-1)c, so the ratio m/e=k/(k-1) is exactly solved for arbitrarily large k subject only to the displayed radial dimension condition. This differs from the earlier double-occupancy theorem in G rows; for k=2 they overlap.

## 4. Shared receiver stars: a genuine triangular nonuniform theorem

Let t_j, D_j be as in Section 2, E>=L. Order all senders in ANY fixed total order. For each receiver j, order its t_j owners as positions p=1,...,t_j. Give each owner at most one sender index s(i) distinct from j (or none). Across a group the assigned indices must be nondecreasing in the global sender order, with unassigned owners placed last. Perturb
    z_i=e_j+eps lambda_i e_s(i)
for assigned owners and leave unassigned owners unchanged; scalars lambda_i nonzero and pairwise distinct within each receiver group. For ordered cross (i,l) with earlier position p and later q, the derivative of the corresponding quotient mismatch is
    lambda_i F_s(i)(x_i,y_l) - lambda_l F_s(l)(x_i,y_l)
(and reversed cross with opposite sign and reversed pair, with unassigned term omitted). If both owners have the same sender, coefficient difference is nonzero. Otherwise the only off-diagonal sender term is LATER in the global sender order.
Assign both ordered cross tests to the sender of the earlier position when it exists. This gives position p a star of capacity 2(t_j-p). Select any subset of these tests (possibly not using all capacity).

For each sender s let N_s be number of selected assigned tests, N_s<=d(t_s). Let J_s be the set of receivers giving at least one such test. Require a packing of disjoint coordinate squares of side t_j for j in J_s inside a rectangle of dimensions a-t_s by b-t_s. Sender s itself is not in J_s. This is a concrete integer condition, e.g. the shelf packing in check.py is sufficient. No common packing across senders is required; these are individual rank witnesses on the common irreducible factor space.

**Theorem B (shared receiving groups).**
    corank <= sum_s (d(t_s)-N_s).                    (4)
In particular, if N_s=d(t_s) for all senders, the full actual mixed span is proved.

Proof. For sender s, work in the quotient by its own t_s directions on both axes. In the packed coordinate squares, specialize all involved receiver x,y vectors to basis vectors along those squares. Their diagonal radial products and selected crossed products are distinct coordinate cells, hence linearly independent. The remaining projected radial factors are freely generic and impose independent scalar tests until saturation. The number of requested products is R-t_s+N_s<= (a-t_s)(b-t_s) whenever N_s>0, by the definition of d(t_s). Thus on a nonempty open the selected tests on D_s have exact rank N_s. These nonempty opens meet for all senders. The block matrix of the selected crossed functional tests is upper triangular with respect to the sender order. In diagonal block s choose N_s domain basis vectors giving an invertible minor. The full square minor obtained by taking all these domain columns and all selected rows is block upper triangular with invertible diagonal blocks. Thus rank >=sum_s N_s on the initial kernel. The first-order rank lemma gives (4) on actual factor data at finite nonzero deformation. This argument allows multiple sources to send to the SAME receiver group; it avoids unjustified general-position assumptions about their projected conormals. QED.

This is a sufficient theorem, not a characterization. For example, imposing one sender per earlier owner makes the full star capacities even. At a perfect budget where total crossed capacity equals total demand and some demands are odd, an exclusive full-star assignment cannot work without splitting at least one star. More general deformations with multiple sending coordinates per owner are not proved here.

The code implements a sequential packing of stars in several orders. To be explicit about the certificate: one may choose the first N_s tests (in a deterministic fixed order) from the stars assigned to s. If a last assigned star exceeds remaining demand, simply discard its unused tests. Nonempty receiver coordinate squares are allocated by horizontal/vertical shelf packing. Thus all conditions of the theorem are auditable, and the search may fail even when another allowed assignment exists.

## 5. Arbitrary strict H3 parameters: a universal arithmetic remainder bound

Official strict range a>=4, a<=b<c<(a-1)(b-1). Set
    L=a+b-2, n=ceil(abc/(L+c)), E=ab-n, delta=E-L,
    k=floor(n/c), r=n-kc, 0<=r<c.
As c<(a-1)(b-1)=ab-L, n>c. Also 2k<=a automatically: with S=L+c<3c,
    ac/2-abc/S = ac(a+c-b-2)/(2S) > a(a-1)/6 >= 2.
So n<ac/2. In particular the uniform theorem is applicable without any additional radial dimension gate. Keep all n radial pairs and take a prefix of kc owners. From (3),
    corank(H3) <= c [E-kL]_+.                      (5)
The original budget n(L+c)>=abc is equivalent to cE<=nL. Consequently
    c(E-kL)<=r L,
and we have the unconditional universal bound
    0<=corank(H3)<= c[E-kL]_+ <= r L.              (6)
Here corank is the generic cokernel dimension of the actual H3 tangent span, i.e. conormal dimension. This theorem applies to EVERY original H3 parameter, with no parity or residue condition. It is not a zero-defect proof when E>kL.

Full sectors:
- n is a multiple of c: r=0, so (6) vanishes, with unbounded k.
- E<=kL: (5) vanishes, even when n is not divisible by c.
- delta is a nonnegative integer multiple of L: E=(h+1)L implies n/c>=h+1 by the budget, so k>=h+1 and (5) vanishes.
The delta<=0 sector is trivial. In all proved sectors the nonzero abc-row actual Jacobian minor has total degree <=2abc; successive root bounds produce integer factor coordinates in {0,...,2abc}, as required by exact official H3.

The condition n divisible c and the exact uniform mixed rank may overlap earlier research by the user or literature. No complete prior-work novelty census is claimed. The proof here is a direct cyclic crossing proof with all occupancy k and no finite seed.

For any other orientation (a',b',c') of the three factors, repeat (5) if 2 floor(n/c')<=min(a',b'). The H3 corank is invariant under permutations, hence minimum of all such valid upper bounds is also valid. This is an optional strengthening, not claimed zero everywhere.

A nontrivial nonuniform example: (a,b,c)=(6,7,8), n=18, L=11, E=24, k=2, r=2; E>kL. Groups sizes [2,2,2,2,2,2,3,3]. The shared routing certificate in check.py is found by deterministic search and yields full rank. The one remaining official exclusion family (6,2h,2h+4) does not contain this example. This is an example of a theorem application, not an assertion that this particular small format was previously unknown.

## 6. Arbitrary ghost families: remaining count at most L-1 over independent threshold

Use prior genuine ghost completion from h3_critical_lines/PROOF.md §6 and h3_pair_cycle/PROOF.md §5; needed input is that the normalized owner line family in each fixed ghost coordinate has dimension n and U_j dimension c; its proof rests on the earlier full-spark line theorem. The exact kernel is
    corank = delta*c-dim(sum_(j=1)^delta U_j).
For any subset J of q ghost indices, retain delta-q other independent scalar pair evaluations as NONparticipating radial labels. R'=n+delta-q=ab-L-q, E'=L+q; the remaining owner conormals are exactly the spans of their q ghost-coordinate lines. The same n owners and same c are retained. Apply uniform prefix theorem (3), with k=floor(n/c), to these actual factors and genuine extra radial pairs. If q<= (k-1)L then E'<=kL, giving injectivity on every such set of lines by the Gale identity. The direct sum of V_j for j in J follows, and so does the direct sum of U_j.

**Theorem C.** For every q<=min(delta,(k-1)L) and EVERY subset J of that size,
    sum_(j in J) U_j is direct.                     (7)
Finitely many nonempty rank opens on one common factor space guarantee simultaneous validity. We have not incorrectly assumed that generic choices in different ghost subsets can be made independently of the owner factors.

When the uniform prefix method has not already proved H3, write h=E-kL>0. Then
    delta=(k-1)L+h,   1<=h<=L-1,   c*h<=rL.
Therefore the remaining gap between the number of simultaneously independent ghost families and the total is AT MOST L-1, independently of the absolute defect and occupancy. A hypothetical nonzero conormal relation must use at least (k-1)L+1 families in this completion. This is a stronger support restriction than the L-family theorem in the pair-cycle predecessor, notably when k is large. It does NOT prove those last h families are independent; the rank upper bound still may be positive.

## 7. Verification and sources

Original paper: Friedland, https://arxiv.org/abs/0805.3777 ; earlier secant induction Abo--Ottaviani--Peterson https://arxiv.org/abs/math/0607191 . The official H3 residual URL https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.H2 could not be fetched on this turn; latest successfully inspected official state in the preceding turn was R1.H1 proved, R1.H2 open. No updated status claimed. Prior local critical-line, pair-cycle, three-arm, row-Gale, pole-transfer, column-completion and uneven-row files were inspected at relevant sections; no exhaustive archive-wide or literature novelty audit.

check.py constructs true pair factors and actual perturbed third factors over GF(1009). It computes the quotient evaluation maps and all cross-functionals, then tests the actual finite perturbation rank and predicted upper bound. 100 uniform mixed controls verified. Arithmetic scan 4<=a<=32, a<=b<=60, b<c<=400, c<(a-1)(b-1) tests uniform suffix remainder gate; it finds 10005 valid formats, 3684 divisible n/c formats, 8982 with E=kL. These counts overlap; they are not new proofs compared to all earlier papers. Smaller nonuniform scan 4<=a<=18, a<=b<=25, b<c<=100 has 8273 candidate cases after screening and finds 633 full shared-star sufficient certificates. Twelve actual nonuniform controls succeed. Finite-field checks supplement rather than replace the symbolic rank proofs. No Lean check or official submission.

Remaining: exact fractional occupancy with arbitrary h (including odd demands and shared-star splitting), and all-family ghost complementarity. The above explicit rank inequalities do not prove unrestricted H3.

## 8. An unbounded nonintegral perfect family with analytic shared-star certificate

Theorem B also proves a symbolic family with genuinely nonintegral n/c, in which the uniform-prefix bound is strictly positive. More general half-integer criterion: let c be even, n=(k+1/2)c, E=(k+1/2)L, k>=2. Suppose an integer t lies in [1,k] and satisfies
    L/2-2k = t(t-1),
and the two squares of sides k and k+1 pack in (a-k)x(b-k), while k fits in (a-k-1)x(b-k-1). Partition c/2 small groups of k owners and c/2 big groups of k+1. Then
    d_small = k(k+1)+t(t-1),
    d_big = k(k-1)-t(t-1).
Use all big senders before all small senders in the global sender order. Pair small and big indices by j modulo c/2. Each big receiver j sends every star to small sender j. Each small receiver j sends its first k-t owner stars to big sender j (total k(k-1)-t(t-1)), and its last t owner stars to small sender j+1 (total t(t-1)), cycling j so no self send (c/2>=2). These shared receiver assignments fill every sender demand exactly, with the claimed packing. Theorem B proves full rank in this entire half-integer sector.

Explicit unbounded family: let t>=5 with t≡2 (mod 3), and set
    k=(2t(t-1)-1)/3,
    a=3k+1, b=4k+2, c=5k+3.
Here k is positive odd, k>=t, c even. Put n=(2k+1)c/2. Direct substitution gives
    L=7k+1, E=(k+1/2)L, n(L+c)=abc,
    4<=a<=b<c<(a-1)(b-1),
    L/2-2k=(3k+1)/2=t(t-1).
The small sender quotient rectangle (2k+1)x(3k+2) packs the squares of side k,k+1 side by side. The big sender rectangle (2k)x(3k+1) fits the single k-square. All conditions hold. Thus every one of these original H3 formats has full rank at the exact critical n. Here n/c=k+1/2 is NOT integral, E-kL=L/2>0, and the number of owner factors per row grows without bound. First format is (40,54,68), n=918. The result is symbolic and does not rely on huge finite matrix checks. The arithmetic script half_integer.py checks 10000 instances to supplement the argument. This is an example of a family covered by the stronger shared-routing method, not a claim of archive-wide novelty.

## 9. Further verification and exact example

The exact routing certificate for (6,7,8), with receiver group labels 0,...,7, is
    t=[2,2,2,2,2,2,3,3],
    assignment=[[3,None],[3,None],[4,None],[5,None],[5,None],[2,None],[1,4,None],[0,2,None]].
A compatible sender order is found by gate() in check.py. For the proof, an edge-order acyclic assignment of these numbers also gives a compatible global order (e.g. sender 1 before 4, sender 0 before 2).
The additional ghost_checks.py exercises actual prefix maps retaining extra radial equations and choosing k>=3, where the L-family predecessor is strictly weaker. Its final small log records six successful mixed full controls. Initial larger-matrix checks were slow and are not included in final reproducible set.

The original H3 public page was successfully reopened (the exact child residual URL was not fetched in this turn). The new proof is not submitted to the public repository and has no Lean validation.
