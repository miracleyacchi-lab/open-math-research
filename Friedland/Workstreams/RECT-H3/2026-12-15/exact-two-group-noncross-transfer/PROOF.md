# Exact two-group transfer, including the non-crossing part

Exact target: `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`. This addresses the mixed-transfer question for one sender and one receiver, not the all-block/all-shape claim. Work over C with the same generic radial pairs and W,K_i,D_S,Q_T as in the question, and write L=a+b−2, E=ab−r. Assume r≤ab.

**Theorem.** Let S,T be disjoint, s=|S|≥1, t=|T|≥1, with s+t≤min(a,b) and r≥a+b−s−1. Take pairwise distinct λ_i for i∈T. The actual transfer
```
D_S → Q_T,  F ↦ [(λ_i F mod K_i)_(i∈T)]
```
has generic rank min(dim D_S, dim Q_T), whether or not Q_T is all-crossing and whether or not D_T=0. Thus the width-two star has exact nullity
```
D(t) + max(0,D(s)−q(t)).
```
Here D(j)=max(0,E−jL+j(j−1)) and q(t)=tL−E+D(t). “Nullity” is the kernel dimension; these formulas are not claims about target codimension if the source and target dimensions differ.

## 1. Before the free diagonals

Normalize the s+t frozen independent pairs to corresponding coordinate vectors by independent invertible changes on A and B. Let x=a−s−t, y=b−s−t, N=r−s−t; all counts are nonnegative. Write the exact star kernel as pairs (F,G) with F killing the S rows and columns and G+λ_iF killing both the ith row and column for i∈T, and both forms vanishing on all radial pairs. For distinct i,j in T, the two equations on cell (i,j) imply F_ij=G_ij=0, because λ_i≠λ_j. The diagonal cell there is already zero. Away from the T block the equations prescribe the T rows and columns of G to be the corresponding entries of −λ_iF, leaving the rest of G free.

Thus prior to the N freely chosen pair cuts, the vector space Z of such tuples has dimension F₀+G₀, with
```
F₀=(a−s)(b−s)−t²,
G₀=(a−t)(b−t)−s.
```
The s subtracted G₀ entries are the frozen radial diagonals of S. The desired nullity is exactly
```
max(0, F₀+G₀−2N, G₀−N).                         (∗)
```
The last two terms are lower bounds by counting the pair constraints, first on all of Z and then on its subspace F=0.

## 2. Upper bound on every stratum

**Independent F,G without a common factor.** Regard them as polynomials in the left and right vector coordinates. Two nonzero polynomials of bidegree (1,1) with no common factor have common-zero locus of codimension at least two: a codimension-one component would yield a common irreducible divisor in a polynomial ring. Thus each independently chosen free pair costs at least two parameters. The projectivized incidence over Z has generic fiber dimension at most F₀+G₀−2N−1 on this stratum (negative means empty).

**Independent F,G with a common factor.** The factor must be linear in only the left or only the right variables, because two independent bihomogeneous forms of bidegree (1,1) cannot share a factor of that full bidegree. In the first case write F=α⊗β, G=α⊗γ, with β,γ independent. The F conditions force α to annihilate the S left factors, and β the S right factors. If α(x_i)≠0 for i∈T, the prescribed row would imply γ+λ_iβ=0, impossible. Hence α annihilates S∪T. For each free pair either α vanishes on its left vector or both β and γ vanish on its right vector. Generic left subsets can give at most a−s−t−1 such vanishings for nonzero α, and generic right subsets at most b−s−1 for nonzero β. These span conditions hold for all subsets at once. But N≥a+b−2s−t−1 by hypothesis, exceeding the sum. The same count works for the right common-factor case after exchanging sides. A zero-dimensional available annihilator rules out that case immediately.

**Dependent tuples.** F=0 leaves a fixed G₀-dimensional coordinate space, and the N generic rank-one evaluations are independent there up to dimension. If F≠0 and G=µF, for every i with µ≠−λ_i the left and right ith rows must vanish. If µ is not any of those finitely many values, F lies in the fixed x-by-y residual space. After the radial cuts this branch is empty if xy≤N and otherwise its projective dimension is at most xy−N (one parameter µ). If µ=−λ_i, the fixed residual F-space has dimension (x+1)(y+1)−1=xy+x+y: keep row/column i together with the residual coordinates and force its own diagonal to zero. The radial evaluations again cut a fixed subspace generically independently. Since G₀=xy+s(x+y)+s(s−1), these strata have the requisite projective upper bound G₀−N−1 whenever x+y≥1. If x=y=0 there is no nonexceptional nonzero F and each exceptional space is zero, so the same bound holds.

All incidences use actual pairs. The finitely many open subset/rank conditions coexist on their common irreducible parameter space. The projective bounds for the strata imply (∗), by taking the maximum and adding one to recover affine nullity.

## 3. Consequences and limits

Indeed G₀−N is the untruncated D(t), and F₀−N is the untruncated D(s) minus t(t−1). Since q(t)=t(t−1)+max(0,−[G₀−N]), (∗) simplifies as stated. For a given F the solution G, when it exists, is a torsor under D_T. Eliminating G yields the claimed exact rank of the transfer. It is not an estimate using only the t(t−1) cross entries.

As a concrete non-crossing check, take the H3 format (a,b,c)=(5,5,7), hence r=12, E=13, L=8, together with s=1,t=2. Then D(s)=5, D(t)=0 and q(t)=3 > t(t−1)=2. The theorem gives transfer rank 3 and residual nullity 2; one independent condition is genuinely outside the cross coordinates. This demonstrates the local rank statement, not a new claim about the global H3 status of (5,5,7).

This result leaves open the general multiple-sender transfer with dependent frozen marks and the universal allocation/Gale conditions of the attachment. It does not redo the H3-to-conormal reduction, the block gluing theorem, or the pre-existing half-width result. No Lean or official submission.
