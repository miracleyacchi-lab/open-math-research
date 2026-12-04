# The anchor equation and an antichain theorem for exact run lengths

For any unitary perfect integer write its odd runs as $b_i,2b_i-1,\ldots,z_i=1+2^{L_i}(b_i-1)$, where the initial exponent is $t_i\ge1$ and all extensions have exponent one. Each regular singleton prime has the unique predecessor $(p+1)/2$ in the support. An anchor is precisely a start of this partition, including every repeated odd prime. Put
$$
 h_i=v_2(b_i^{t_i}+1),\quad H=\sum h_i,\quad L=\sum L_i,\quad
 U=\prod_i (b_i^{t_i}+1)/2^{h_i},\qquad V=\prod_i b_i^{t_i-1}.
$$
Each extension contributes exactly one binary unit. Telescoping the ratios along each run gives the following equivalent test for a proposed collection of disjoint prime paths with the specified anchor types:
$$
 a=H+L-1,\qquad V\prod_i [1+2^{L_i}(b_i-1)]=(2^a+1)U .
$$
Indeed each full run contributes $2^{L_i}(b_i^{t_i}+1)/(b_i^{t_i-1}z_i)$ to the abundance. Substitution gives both implications. The [earlier decomposition](../global-budget-20261204/ANCHORS.md) underlies this normalization. It eliminates the middle vertices only after validity of the paths has been checked.

**Rigidity theorem.** With anchor bases and exponents fixed, the possible length vectors of distinct unitary perfect numbers are pairwise incomparable in the coordinatewise order, with the single exception $6\to60$.

Suppose the lengths of an exact solution are increased in at least one place, no length is reduced and the result is again exact. Write $K$ for the total added length. The new binary exponent is $a+K$. For each lengthened run its old tip $z$ acquires one new copy of $z$ in the shifted factor of its regular successor $2z-1$. The old odd blocks and their exponents all persist, and the required exponent at $z$ stays fixed. Therefore $v_z(2^a+1)>v_z(2^{a+K}+1)$ and $z\le 2^a+1$. This accounts even for a tip that is a repeated anchor.

Add the new vertices one at a time along the first changed run, increasing the dyadic exponent by one per step. At binary exponent $v$ and current tip $z$, the ratio of new to old unitary abundance is
$$
 \frac{2^{v+1}+1}{2^{v+1}+2}\,\frac{2z}{2z-1}.
$$
It exceeds, equals or falls below one according as $z$ is less than, equal to or above $2^v+1$. During extension of one run, the difference $(2^v+1)-z$ doubles at each step. Every other changed run starts with its old tip still $\le2^a+1$, strictly below the binary source by the time the second run begins. Thus none of these steps can decrease abundance and if two runs change at least one step strictly increases it. From exactness at both ends only one run can change, and its original tip must equal $2^a+1$. Both $2^a+1$ and its first successor $2^{a+1}+1$ are primes. For a prime of the form $2^k+1$, $k$ is a power of two, because any odd factor greater than one in $k$ yields an algebraic factorization. The sole consecutive powers of two are 1 and 2, hence $a=1$ and the original tip is 3. At $v_2(N)=1$ the known possibilities are 6 and 90, with respective tips 3 and 5; see [Subbarao, Cook, Newberry and Weber, Theorems 1–2](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf). One extension at 3 gives 60; a second would require 9 to be prime. This establishes the only exception. The conclusion leaves open incomparable vectors and creation of new anchors.

The [Lean comparison](AnchorExtension.lean) proves all three signs and persistence for a single run of any length. The [exact checker](verify_hub_minors.py) reconstructs the anchor equation on all five known examples. Its $m$ values are 1,1,1,2,7.
