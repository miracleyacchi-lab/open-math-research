# Wide first-layer terminal

**M.** Under strict H3, a ≥ 44, b ≥ 44a, E = L+f, f ≥ 4 and 10f ≤ 3L, the exact original integer GridSpan holds. The backward intersection estimate from actual failure bounds the same contact chart that incurs the fully realized shared-tail bill. All numerical layout requirements and ceiling effects are proved internally.

**O.** The theorem is a strict-domain terminal with stated dimension limits. It is not the complete unrestricted H3 result; it does not cover the other first-layer widths by itself.

## Lean map

* `ReverseCharge56.reverse_charge56` (in the base) constructs the common tangent lift from actual failure. `LargeFirstPrice57.first_batches57`, `batch_scale57`, `shifted_price57` and `batch_clash57` supply the numerical choices and contradiction.
* `FoldLayout52` supplies coordinate rank-one products. `FoldRestriction52.fold_dimension52` factors all projected demands through a single space of linear maps. `ControlMatrix57` proves openness by one matrix for all wires. `OwnerBill57` gives the bill from actual differentiation and coefficient-kernel interpolation. `LiftControl58` lifts one quotient-level witness to this open without assuming radial independence.
* `ChainSlots58`, `CellChain58` and `KernelChain58` define the labels, the rank-one specialization and the explicit quotient eliminator. `Vandermonde58` proves both the per-owner tangent kernel inclusion and simultaneous interpolation with an outsider. `SwingChain59` assigns all scalar columns and all common tails. `PasteChain59` places them into one operator and pays the endpoint gluings. `FirstWide59` converts these coordinates to the actual owner test. The intermediate `shared_grid59` takes an explicit layout and a scalar inequality. Both are proved internally in `first_wide59`; neither is an input of that terminal.
* The Lean namespace is `RectangularH3.FortyEight`; file names group declarations and are not parts of the declaration names. `GridSpan a b c (expected a b c)` uses the original integer grid. No determinant search or changed grid size occurs in the argument.

Strict H3 conventions: t=L, E=ab-r=t+f=b+d where d=a-2+f,
σ=rt-cE. In the terminal a≥44, b≥44a, f≥4, 10f≤3t.
The paper's FULL_MULTIBATCH setting inspires the construction. No dominance
of a tuple of Grassmannians or specialization of a label-dependent contact
plane to a particular witness is needed.

## I. Descending flags, including nonzero common directions

Assume genuine defect. Use charged_sharp36 and layer_charge36: in the
radial quotient V of dimension E take S=wordSpanQ of dimension H,
Y_i lying in P_i=T_i∩S with dim P_i=M, J_i=(T_i+S)/S of dimension w=t−M.
Write g=E−H−w>0. Here T_i are actual projected tangents, of dimension t.
We know H+c≤r and w<c. The space W(B)=layer34 S T Y B consists of
v_i∈T_i with v_i mod S=D(Y_i)∈B for some D:S→V/S satisfying D(P_i)⊆J_i.
The verified strict charge is σ+cH<dim W(top); dim W(0)≤rM.

For each subset I let U_I=intersection of J_i over I (U_empty=V/S).
Their dimensions depend only on |I| on a common open, by the same chart
and permutation argument as for ordinary flags. Let U=U_all, j=dim U.
For i∉I let R=I∪{i}. If |R|≤c the word entries outside R span S, by
erased_span39. When D(Y_l)∈U_I for all l, D(P_i) lies in U_R. Choose
a basis of S/P_i among outside entries. Compared with W(U_R), the
images of those entries cost at most dim U_R−dim U_(R+l) each, since
U_I∩J_l=U_(I+l) and U_(I+l)∩U_R=U_(R+l). Hence

    dim W(U_I) ≤ dim W(U_R)+(H−M)(dim U_R−dim U_(R+l)).

This is layer_gain34 with the reversed flag. Stop if the two dimensions
are equal: by symmetry U_R lies in every J_l so U_R=U. Otherwise descend.
The initial rank dim U_{i}=w<c ensures |R|≤c throughout; c<r leaves l.
The sum telescopes, while W(U) costs at most rM+Hj by layer_gain34. Thus

    σ+cH < rM+Hj+(H−M)(w−j).

Lift U back to S' containing S and put H'=H+j, M'=M+j, w'=w−j.
Since c+H≤r this implies σ+cH'+M'w'<rM'+H'w', and g is unchanged.
Neither j=0 nor w'>0 is required.
Substitution gives (r-c-H')w'<c g−M'w', equivalently

    (r-E-(c−t)) w'<(c−w')g.

Using r t≥E c gives f(c−t)w'<t(c−w')g. Also
(c−w')H'<rM'≤(c(E+1)+t)M'/t. These are the gap and price used below.

## II. Open control criterion

Fix k marked labels. At each prescribe arbitrary images of a list of t=L tangent samples
from fixed velocity coefficients, not necessarily a basis. Targets are modulo the
sum of ALL radials Z and this individual tangent. Prescribe in addition
arbitrary images of all r radial vectors, targets modulo Z for selected
owners and modulo Z+T_o for outsiders. Require that all prescriptions
are simultaneously met by a linear endomorphism of A⊗Y. This is open:
append the cost generators at every slot to the matrix of evaluations.
No independence or spanning assumption on the samples, either within or
across labels, is needed for the dimension argument.

At generic marks apply this with radial targets zero. Write B for the inverse
image in A⊗Y of S' and P_i for the synthesis map from the t coefficient slots
to the marked tangent. Modulo B its rank is at most w', so choose M'=t−w'
independent coefficient vectors in the kernel. Extend prescribed target
values on those vectors linearly to the coefficient space. Their images under
P_i belong to B, and no independence of the images is needed. Outsider
outputs are tangent motions
modulo Z and are represented by honest mark velocities; selected
velocities vanish. Differentiate a generic equation chart of the inverse
image of S' in A⊗Y. The derivative of the layout minus the actual motion
of S' kills the radials and hits the desired targets modulo S'+T_i on
each selected contact (differentiate the selected tangent section;
its derivatives remain in that tangent since selected marks are fixed).
Consequently Hom(S',V/S') surjects onto the product of kM' copies of
the respective g-dimensional targets:

    k M' g ≤ H'(g+w').

The common intersection chart is enough; no maximality of S' is required
in this step. The argument parallels FoldDerivative52 and FoldAssembly52,
with individual output costs and zero selected radial values.

## III. Explicit shared-tail witness for n batches of h labels

Assume 2n+1≤a, k=nh and b≥k+(h+2)d. Split Y as k scalar coordinates y_i,
d chains of h+2 positions 0,...,h+1, and any spare coordinates. Write C
for the sum of chain and spare columns. Let output coordinates be Y⊕D,
dim D=d, with one D endpoint after each chain. Define a quotient F by
rows 0, p_g, q_g for each g∈Fin n and spare rows. F_0 is inclusion.
Choose pairwise distinct positive θ_g and globally distinct positive β_i.
For each chain, omitting its index, let

    B_g v_j=θ_g v_j+v_(j+1) (j≤h); B_g v_(h+1)=endpoint;
    C_g v_j=j v_j+j(B_g−θ_g I)v_j .

These are F_pg, F_qg, zero on spares. For scalar y_i belonging to group
g, let F_pg y_i=λ_i y_i, λ_i=β_i+θ_g; all other p rows give 0.
All q and spare rows give y_i on scalar columns. Spare rows vanish on C.
The selected radial is (p_g−λ_i 0)⊗y_i. Here 0 denotes the base vector.

Radial basis in ker F:
* for every scalar i and every nonbase row l, take
  (l−μ_(il) 0)⊗y_i with μ determined above, including selected radials;
* on each chain in each group, writing p'=p_g−θ_g 0, take
  (q_g−j 0−j p')⊗v_j for every j, and
  (q_g−j 0−(j+1)p')⊗(v_j+v_(j+1)) for j≤h;
* glue the shared endpoint by (p_g−p_first)⊗v_(h+1), for each chain
  and nonfirst group. For spare columns and zero rows on C use coordinate
  radials.

All are killed by F. Modulo them reduce the q rows, then adjacent sums
give p'⊗v_j=0⊗v_(j+1) for j≤h. Last p cells are identified by glue.
Thus only the base row and d endpoints remain, independent by F. There
are ab−b−d=r listed radials, so they are a basis. For arbitrary exterior
targets first choose a map assigning those values on that basis and
subtract its contribution on the selected slots. It remains to realize
arbitrary prescribed slot outputs modulo the relevant selected tangent,
with selected radial images zero and outside radial images tangent.

On the selected label i the tangent image is the scalar subspace plus
(B_g−λ_i I)C. Its quotient is measured by d coordinates K_i: on each
chain K_i(v_j)=β_i^j, K_i(endpoint)=λ_i β_i^(h+1), with K_i zero on
spares and scalar columns. This is exact by elimination along the chain,
as λ_i≠0. Each h-tuple K_i in a group can be prescribed freely using only
the first h chain slots; including one other K_l uses h+1 positions,
by Vandermonde. All calculations below are inside output Y⊕D; lift a
resulting linear motion arbitrarily through F.

On C take base motion 0. For group g choose S_g:C→C with image supported
on chain slots 0,...,h−1 only. Extend S_g by 0 on endpoints and scalar
columns. On p_g,q_g take the commutators S_g F_l−F_l S_g. For a core
radial x⊗v in that group's three rows the motion is −F_x S_g v, hence
admissible. On a glue radial the output is a difference of images
B_g S_g v and B_first S_first v, supported on slots 0,...,h; these lie
in the image of B_g−B_first since θ_g≠θ_first. On spare rows take zero.
For label i in that group and any v∈C the slot x_i⊗v now has value
K_i S_g (pr_C B_g−λ_i I)v. The parenthesis is invertible triangular,
so the h independent K_i restrictions prescribe S_g simultaneously.

For scalar column y_j in group h0 choose images U_0,U_l of e_0⊗y_j,
e_l⊗y_j. Put U_ph0=λ_j U_0. Choose K_i U_0 for i in group h0 to
give the base first-arm target at j and all the group mates' targets
on y_j, using factors λ_j−λ_i. For g≠h0 put U_pg=B_g v. To prescribe
the h labels in g on y_j it suffices to prescribe K_i v since
K_i(B_g v−λ_i U_0)=λ_i K_i(v−U_0). Also prescribe the j first-arm
target K_j B_g v. On chain slots 0,...,h we have K_j B_g=(θ_g+β_j)K_j.
Thus h+1 independent evaluations suffice. The outside radial is tangent
by construction. For every q or spare row l put U_l=U_0+(F_l−I)v with
v supported in the first slot on each chain; F_l v=0, so the j target
is arbitrary and its radial output is again tangent. This supplies all
slots x_i⊗Y_except_i, e_l⊗y_i for l≠p_g, as required.

## IV. Numeric range and constants

Choose n=floor((a−1)/2), h=floor((b−2d)/(n+d)), k=nh. Then n≥21,
n+3d≤b since 2n≤a−1, d=a−2+f, f≤3t/10, b≥44a. Thus h≥1 and the
layout fits. Also h(n+d)>b−n−3d. From r t<E c+t+c, t≥400 and
10f≤3t we obtain 400r≤521c+400. As r=a b−t−f, t≤a+b, a≥44,
b≥44a this implies c≥32t. No divisibility condition is used.

For 4≤f≤7, we have 4nf≥5(n+d), from n≥21 and d≤2n+f.
Moreover 111t≤125h(n+d), from the lower bound on h(n+d), the bound
n≤a/2, d≤a+5 and b≥44a. Hence 100kf≥111t and 100f≤t.
For 8≤f≤a, we have 4nf≥9(n+d), 37t≤45h(n+d), giving 20kf≥37t.
For f>a we have 8(n+d)≤nf. If 4d≤b, use 37t≤160h(n+d); if 4d>b,
use kf≥21f>21(b/4−a), again obtaining 20kf≥37t.

Use unprimed letters now for the lifted chart, so M>0 and g>0. The
corrected price and c≥32t give

    31 f w ≤ 32 t g,       31 t H ≤ 32(t+f+2) M.

If 100f≤t and 100kf≥111t, they imply 20H≤21M and
20f(g+w)≤21tg. Since (21/20)² < 111/100 this contradicts the
differential bound kMg≤H(g+w). Otherwise use 20kf≥37t and 10f≤3t
to get 40H≤54M and 40f(g+w)≤54tg. This time (54/40)² < 37/20.

## What this checks

The local source closure has 211 project modules; 199 are referenced byte-for-byte at Git commit `3c618c2f34de12714e86fffd405429fbfcdf6085`, and 12 new Lean sources and their original logs are included here. All 12 new modules passed the compiler (warnings as errors). Only FirstWide59 and FoldLayout52 have individual `leanchecker -v` logs against built imports in this packet. Ten intermediate modules are compiled but are **not** claimed individually replayed. Printed axiom lists are subsets of propext, Classical.choice, Quot.sound. This is not a fresh kernel replay of all upstream dependencies, an external checker result, or a complete proof of the unrestricted target.

## Reproduction

With Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies already on LEAN_PATH, run from this directory. The repository passed to restore.py must contain the base commit, not merely a shallow checkout of a newer one.

```sh
set -e
sha256sum -c SHA256SUMS
python3 restore.py /path/to/open-math-research build
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/build${LEAN_PATH:+:$LEAN_PATH}"
cd build
sha256sum -c ../INPUT_SHA256
while IFS= read -r m; do
  lean -j1 -M3600 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean"
done < ../ORDER
while IFS= read -r m; do leanchecker -v "$m"; done < ../DELTA_ORDER
```

The reconstruction tool verifies each source SHA256 and Git blob before writing it. The local binary hashes document the original output and are not a portability guarantee.
