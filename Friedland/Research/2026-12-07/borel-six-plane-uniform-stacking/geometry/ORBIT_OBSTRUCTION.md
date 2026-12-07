# Why one hyperplane-stabilizer orbit cannot yield the three-row rate

2026-12-07 JST. This rules out a restricted proof strategy. It is not a rank obstruction for the full actual Schur family and does not apply to the subsequent reserve-three/Borel construction.

## 1. Representation and the one-dimensional socle

Let A,B,C have dimensions a,h,h. Fix nonzero covectors alpha,beta,chi and constrain all common mixed factors to their kernels. Let K be the exact common marked-core conormal. Then

\[
F_0=\alpha\otimes\beta\otimes\chi\in K.
\]

Let G be the product of the three groups fixing those hyperplanes pointwise. K is G-invariant, and the line spanned by F0 is invariant. Choose complements e_A,e_B,e_C on which the covectors equal one. Each element of a factor group fixes the hyperplane and sends its complement vector to an arbitrary vector with nonzero complement component.

For a fixed actual three-row Schur space E inside K*, suppose E detects F0. Choose a basis R0,R1,R2 with R1(F0)=R2(F0)=0. If E fails to detect F0, every translate of E also fails, so an orbit-only stack can never fill K*.

## 2. Exact bound on the two lower orbit modules

Identify K* with a quotient of A tensor B tensor C. Any representative of R1 or R2 has zero e_A tensor e_B tensor e_C coefficient. This property is independent of representative because F0 annihilates K-perp.

Decompose a representative according to which of its factors use the distinguished complement vector. There is no three-complement term. Under G, the spans contributed by the remaining seven types have dimensions at most

\[
1,\quad a,\quad h,\quad h,\quad ah,\quad ah,\quad h^2.
\]

For example, a two-complement term `e_A tensor e_B tensor c0` transforms to `w_A tensor w_B tensor c0`, whose span has dimension at most ah. A one-complement term has one freely varying vector and a fixed two-factor tensor. Passing to the quotient K* can only lower these dimensions.

Consequently each of R1,R2 has orbit-span dimension at most

\[
C_2=1+a+2h+2ah+h^2.
\]

Let M be the sum of these two orbit spans. It is a fixed subspace of dimension at most2C2. A stack of q blocks from the orbit of E lies in M plus the span of the q translated R0 vectors. Therefore

\[
\boxed{\operatorname{rank}(\text{q orbit blocks})
\le q+2+2a+4h+4ah+2h^2.}
\]

For the nu3 hyperplane family `a=4u+3,h=2u+2`, the additive term is exactly

\[
40u^2+88u+48.
\]

Its core dimension is `Z=16u^3+20u^2+u-3`. Any such orbit-only proof of full rank must therefore use

\[
q\ge Z-(40u^2+88u+48).
\]

In particular a single orbit cannot yield `q=Z/3+O(a^2)` as u grows. A fixed finite number c of seed orbits only replaces the quadratic term by c times that term; it does not change this leading cubic obstruction.

## 3. A sharper observation for the unperturbed star/E gadget

At the originally displayed star/E specialization, the two E-surplus rows vanish on the entire subspace

\[
W=A^*\otimes\beta\otimes\chi\subset K.
\]

Their representatives have no component anywhere in `A tensor e_B tensor e_C`, so the h^2 term above is also absent. Their combined orbit span is bounded by `2+2a+4h+4ah=32u^2+72u+40`. This sharper statement is tied to that unperturbed specialization and must not automatically be carried through generic mark perturbation. The preceding one-dimensional-socle bound DOES survive such perturbation and is the robust obstruction.

## 4. How the new route avoids it

Fixing only one unused covector per factor makes the highest complement sector one-dimensional, forcing two of three rows to have degree at most two under the orbit action. Reserving THREE unused covectors in every factor instead gives a27-dimensional highest complement sector. The six coordinate three-plane detectors can then have rank three there, and the Borel argument uses the whole actual pure-parameter family. Neither step is limited to translates of one codimension-one seed. Thus the uniform gadget/Borel proof is not contradicted by this note.
